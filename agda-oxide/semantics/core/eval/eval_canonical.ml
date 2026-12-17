module Operands = Eval_operands

(* A closed term of an inductive type reduces to a constructor when every
   definition it can unfold is total and visible. If the type has a single
   constructor without fields, that constructor is the result, so a call
   with closed arguments need not run. Agda never evaluates such a proof
   unless something observes it; the eager evaluator would compute it in
   full. *)

let reachable_budget = 65_536
let closed_budget = 4_096

(* The arguments before the result, when the result type is headed by a
   datatype with exactly one constructor and that constructor has no
   fields. Indices do not matter: a closed proof of an empty instance
   cannot exist. *)
let single_result st type_ =
  let rec strip arity = function
    | Term.Pi (_, _, codomain) -> strip (arity + 1) codomain
    | result -> (
        match Term.spine_view [] result with
        | Term.Def data, _ when data >= 0 && data < st.Term.global_count -> (
            match st.globals.(data).Term.definition with
            | Term.Datatype { Term.constructors = [| constructor |]; _ }
              when (Term.constructor_info st constructor).Term.fields = 0 ->
                Term.Single_result
                  { arity; constructor; confirmed = -1; refuted = -1 }
            | _ -> Term.Terminating)
        | _ -> Term.Terminating)
  in
  strip 0 type_

let record_checked st id =
  let global = Term.global st id in
  match global.Term.definition with
  | Term.Function { Term.tree = Some _; _ } when not global.sealed ->
      global.canonical <- single_result st global.type_
  | _ -> ()

(* Every definition the call can unfold has passed termination checking,
   is visible and has its clauses. Datatypes, constructors and level
   operations are inert. A postulate, an unsolved or unread metavariable,
   any other primitive or an exhausted budget refutes. *)
let reaches_only_checked st id =
  let visited = Hashtbl.create 64 in
  let budget = ref reachable_budget in
  let exception Refuted in
  let spend () =
    decr budget;
    if !budget <= 0 then raise_notrace Refuted
  in
  let rec definition id =
    if id < 0 || id >= st.Term.global_count then raise_notrace Refuted;
    if not (Hashtbl.mem visited id) then (
      Hashtbl.add visited id ();
      spend ();
      let global = st.globals.(id) in
      match global.Term.definition with
      | Term.Datatype _ | Term.Constructor _ -> ()
      | Term.Primitive (Term.Level_suc | Term.Level_max | Term.Level_zero) -> ()
      | Term.Function { Term.tree = Some tree; _ }
        when (not global.sealed) && global.canonical <> Term.Unchecked ->
          clauses tree
      | Term.Function _ | Term.Axiom | Term.Primitive _ -> raise_notrace Refuted)
  and clauses = function
    | Term.Body body -> term body
    | Term.Bind rest -> clauses rest
    | Term.Bound (bound, rest) ->
        term bound;
        clauses rest
    | Term.Split { branches; _ } ->
        Iarray.iter (function Some (_, t) -> clauses t | None -> ()) branches
    | Term.Split_literal { cases; fallback; _ } ->
        Iarray.iter (fun (_, t) -> clauses t) cases;
        clauses fallback
    | Term.Unreachable -> ()
    | Term.Copattern { fields; _ } -> Iarray.iter definition fields
  and term t =
    spend ();
    match t with
    | Term.Var _ | Term.Lit _ -> ()
    | Term.Def id | Term.Con id -> definition id
    | Term.Meta _ -> raise_notrace Refuted
    | Term.App (fn, argument) ->
        term fn;
        term argument
    | Term.Lam (_, body) -> term body
    | Term.Pi (_, domain, codomain) ->
        term domain;
        term codomain
    | Term.Proj (record, _, _) -> term record
    | Term.Sort
        (Term.Universe level | Term.Proposition level | Term.Strict level) ->
        term level
    | Term.Sort
        ( Term.Omega _ | Term.Strict_omega _ | Term.Proposition_omega _
        | Term.Interval_universe | Term.Level_universe | Term.Size_universe ) ->
        ()
  in
  match definition id with () -> true | exception Refuted -> false

(* No variable, metavariable, function or stuck call occurs in the value.
   Retained calls stand for their results. *)
let closed st arguments =
  let budget = ref closed_budget in
  let rec value v =
    decr budget;
    !budget > 0
    &&
    match v with
    | Term.VLit _ -> true
    | Term.VCon (_, fields) -> operands fields
    | Term.VCall (_, _, result) -> value result
    | Term.VLevel (_, atoms) -> atoms = []
    | Term.VSort
        (Term.VUniverse level | Term.VProposition level | Term.VStrict level) ->
        value level
    | Term.VSort _ -> true
    | Term.VDef (data, spine) ->
        data >= 0
        && data < st.Term.global_count
        && (match st.globals.(data).Term.definition with
           | Term.Datatype _ -> true
           | _ -> false)
        &&
        let rec elims = function
          | [] -> true
          | Term.EApp operand :: rest ->
              value (Operands.force_operand st operand) && elims rest
          | Term.EProj _ :: _ -> false
        in
        elims spine
    | Term.VRigid _ | Term.VFlex _ | Term.VBlocked _ | Term.VLam _ | Term.VPi _
    | Term.VField_transport _ | Term.VPending _ ->
        false
  and operands = function
    | [] -> true
    | operand :: rest ->
        value (Operands.force_operand st operand) && operands rest
  in
  List.for_all value arguments

(* Only plain evaluation: conversions that infer from calls, captures,
   rewriting and Cubical sessions read the evaluated proof itself. *)
let[@inline] plain st =
  st.Term.call_inference = Term.Unique
  && st.operand_capture = None && st.faces.path < 0
  && not (Operands.rewriting_active st)

let shortcut st (global : Term.global) id arguments =
  match global.Term.canonical with
  | Term.Single_result result
    when List.compare_length_with arguments result.arity = 0
         && (not global.sealed) && plain st && closed st arguments ->
      let epoch = st.retractions in
      let confirmed =
        if result.confirmed = epoch then true
        else if result.refuted = epoch then false
        else if reaches_only_checked st id then (
          result.confirmed <- epoch;
          true)
        else (
          result.refuted <- epoch;
          false)
      in
      if confirmed then (
        Term.tick st;
        This (Term.VCon (result.constructor, [])))
      else Null
  | _ -> Null

let[@inline] qualifies (global : Term.global) =
  match global.Term.canonical with
  | Term.Single_result _ -> true
  | Term.Unchecked | Term.Terminating -> false
