include Term_occurrences

exception Unbounded_reads

(* The cells [term] reads under [depth] binders, as a mask by de Bruijn
   index. A tactic, an index past the mask or exhausting the shared node
   budget [remaining] reads every cell. *)
let term_reads remaining depth term =
  let rec visit depth mask term =
    decr remaining;
    if !remaining < 0 then raise Unbounded_reads;
    match term with
    | Var index when index >= depth ->
        let slot = index - depth in
        if slot >= Sys.int_size - 2 then raise Unbounded_reads
        else mask lor (1 lsl slot)
    | Var _ | Def _ | Con _ | Meta _ | Lit _ -> mask
    | Lam (binder, body) -> visit (depth + 1) (bound depth mask binder) body
    | Pi (binder, domain, body) ->
        visit (depth + 1) (visit depth (bound depth mask binder) domain) body
    | App (fn, argument) -> visit depth (visit depth mask fn) argument
    | Proj (record, _, _) -> visit depth mask record
    | Sort (Universe level | Proposition level | Strict level) ->
        visit depth mask level
    | Sort
        ( Omega _ | Strict_omega _ | Proposition_omega _ | Interval_universe
        | Level_universe | Size_universe ) ->
        mask
  and bound depth mask binder =
    match (binder.tactic, binder.transport_levels) with
    | Some _, _ -> raise Unbounded_reads
    | None, Open_levels (domain, codomain) ->
        visit depth (visit depth mask domain) codomain
    | None, (Unknown_levels | Closed_levels _) -> mask
  in
  match visit depth 0 term with mask -> mask | exception Unbounded_reads -> -1

(* The call position of the argument in cell [index], or [-1] for a
   constructor field. *)
let rec argument_origin index = function
  | o :: rest -> if index = 0 then o else argument_origin (index - 1) rest
  | [] -> -1

let rec fields_origins count origins =
  if count = 0 then origins else fields_origins (count - 1) (-1 :: origins)

(* The arguments that neither the body reads, by [mask], nor a split on this
   path observed. *)
let rec unread_arguments mask observed index unread = function
  | [] -> unread
  | o :: rest ->
      let read =
        mask = -1 || (index < Sys.int_size - 2 && mask land (1 lsl index) <> 0)
      in
      let unread =
        if o >= 0 && (not read) && observed land (1 lsl o) = 0 then
          unread lor (1 lsl o)
        else unread
      in
      unread_arguments mask observed (index + 1) unread rest

(* Annotate each path of a case tree with what its body reads, and collect
   the arguments that some path discards. [origins] gives, for each cell by
   de Bruijn index, the call position of the argument it holds. [observed]
   marks the positions split on along this path, and [next] is the position
   of the next bound argument. *)
let rec demand_tree budget origins size next observed tree =
  decr budget;
  if !budget <= 0 then #(Demand_stop, 0)
  else
    match tree with
    | Body body ->
        let reads = term_reads budget 0 body in
        #( Demand_body { body; reads },
           unread_arguments reads observed 0 0 origins )
    | Bind rest ->
        if next >= Sys.int_size - 2 then #(Demand_stop, 0)
        else
          let #(rest, discards) =
            demand_tree budget (next :: origins) (size + 1) (next + 1) observed
              rest
          in
          #(Demand_bind rest, discards)
    | Bound (Var index, rest) when index < size ->
        let origins = argument_origin index origins :: origins in
        let #(rest, discards) =
          demand_tree budget origins (size + 1) next observed rest
        in
        #(Demand_alias { index; rest }, discards)
    | Split { slot; branches; _ } when slot >= 0 && slot < size ->
        let o = argument_origin (size - 1 - slot) origins in
        let observed = if o >= 0 then observed lor (1 lsl o) else observed in
        let discards = ref 0 in
        let branches =
          Iarray.map
            (function
              | None -> None
              | Some (count, subtree) ->
                  let #(demand, d) =
                    demand_tree budget
                      (fields_origins count origins)
                      (size + count) next observed subtree
                  in
                  discards := !discards lor d;
                  Some (count, demand))
            branches
        in
        #(Demand_split { slot; branches }, !discards)
    | Bound _ | Split _ | Split_literal _ | Unreachable | Copattern _ ->
        #(Demand_stop, 0)

(* A call plan for a function some of whose arguments go unread on a path. *)
let demand_plan source =
  let #(demand, discards) = demand_tree (ref 65_536) [] 0 0 0 source in
  let rec arity count = function
    | Bind rest -> arity (count + 1) rest
    | _ -> count
  in
  if discards = 0 then Ordinary_call
  else Demand_call { source; demand; discards; arity = arity 0 source }

(* The shortest way to run a call of the function with this case tree. *)
let compile_call = function
  | Bind
      (Split
        {
          slot = 0;
          data;
          branches = [: Some (0, Body (Def no)); Some (0, Body (Def yes)) :];
          _;
        }) as source ->
      Family_call { source; data; no; yes }
  | Bind after_first as source ->
      let rec scan remaining_binders = function
        | Bind next when remaining_binders < 31 ->
            scan (remaining_binders + 1) next
        | Body (Proj (Var 0, field, projection)) ->
            Field_call { after_first; remaining_binders; field; projection }
        | _ -> demand_plan source
      in
      scan 0 after_first
  | _ -> Ordinary_call
