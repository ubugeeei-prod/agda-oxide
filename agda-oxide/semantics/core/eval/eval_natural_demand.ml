module Deferred = Eval_deferred
module Naturals = Eval_naturals
module Operands = Eval_operands

(* A wide natural may measure a proof by structural recursion even when
   the computation projects only the numeric witness. Follow delayed
   arguments through calls and constructor fields until a split, a
   projection or arithmetic needs them. Cells live for one attempt, never
   in the session, so a meta rollback cannot leave a stale result. *)
type cell = { mutable content : content }

and content =
  | Delayed of cell list * Term.term
  | Original of Term.operand
  | Ready of head

and head =
  | Number of Term.literal
  | Constructor of int * cell list
  | Function of int * cell list
  | Lambda of cell list * Term.term

exception Unsupported

let stop () = raise_notrace Unsupported
let ready head = { content = Ready head }

let attempt ~indexed engine st env body =
  let depth = st.Term.depth in
  (* Leave fuel for ordinary evaluation on fallback. Bound retained cells
     by visits, and bound wide arithmetic separately since each result
     can retain up to [Term.Wide.max_bytes] bytes. *)
  let limit = if indexed then 1 lsl 24 else 524_288 in
  let floor = st.fuel - min (st.fuel / 2) limit in
  let wide = ref 8_192 in
  let step () =
    if st.fuel <= floor then stop ();
    Term.tick st
  in
  let enter () =
    if st.depth >= st.max_depth || st.depth - depth >= 2_048 then stop ();
    Term.enter st
  in
  let number = function
    | Term.Nat _ as n -> Number n
    | Term.Wide_nat _ as n ->
        if !wide = 0 then stop ();
        decr wide;
        Number n
    | _ -> stop ()
  in
  let original env =
    List.map
      (fun operand ->
        step ();
        { content = Original operand })
      env
  in
  let[@tail_mod_cons] rec prepend xs ys =
    match xs with
    | [] -> ys
    | x :: rest ->
        step ();
        x :: prepend rest ys
  in
  let rec lookup env index =
    step ();
    match env with
    | [] -> stop ()
    | cell :: rest -> if index = 0 then cell else lookup rest (index - 1)
  in
  (* Forwarding a variable shares the very same cell across calls. *)
  let delay env = function
    | Term.Var index -> lookup env index
    | term -> { content = Delayed (env, term) }
  in
  let memoize cell head =
    cell.content <- Ready head;
    head
  in
  let rec force cell =
    match cell.content with
    | Ready head -> head
    | Original operand ->
        memoize cell (value (Operands.force_operand st operand))
    | Delayed (env, term) ->
        enter ();
        let head = eval env term [] in
        st.depth <- st.depth - 1;
        memoize cell head
  and value = function
    | Term.VLit literal -> number literal
    | Term.VCon (id, fields) -> Constructor (id, original fields)
    | Term.VLam (_, closure) -> Lambda (original closure.Term.env, closure.body)
    | _ -> stop ()
  and eval env term args =
    step ();
    match term with
    | Term.App (fn, arg) -> eval env fn (delay env arg :: args)
    | Term.Def id -> call id args
    | Term.Con id when id = st.nat_zero && args = [] -> Number (Term.Nat 0)
    | Term.Con id -> apply (Constructor (id, [])) args
    | Term.Var index -> apply (force (lookup env index)) args
    | Term.Lam (_, body) -> apply (Lambda (env, body)) args
    | Term.Meta id -> (
        match st.metas.(id).Term.solution with
        | None -> stop ()
        | Some result -> apply (value result) args)
    | Term.Proj (receiver, field, _) -> (
        enter ();
        let record = eval env receiver [] in
        st.depth <- st.depth - 1;
        match record with
        | Constructor (id, fields) ->
            let info = Term.constructor_info st id in
            let data = Term.datatype_info st info.datatype in
            if
              (not data.record) || field < 0 || field >= info.fields
              || Term.irrelevant_field data field
              || List.compare_length_with fields info.fields <> 0
            then stop ();
            apply (force (lookup fields (info.fields - 1 - field))) args
        | _ -> stop ())
    | Term.Lit literal when args = [] -> number literal
    | Term.Lit _ | Term.Sort _ | Term.Pi _ -> stop ()
  and apply head args =
    match (head, args) with
    | _, [] -> head
    (* Tail applications retain no continuation. Calls and body visits
       still consume fuel. Forcing a delayed cell or projecting its
       receiver keeps the depth guard until evaluation returns. *)
    | Lambda (env, body), arg :: rest -> eval (arg :: env) body rest
    | Constructor (id, []), [ arg ] when id = st.nat_suc ->
        number (Term.natural_add (natural arg) (Term.Nat 1))
    | Constructor (id, fields), _ ->
        Constructor
          ( id,
            List.fold_left
              (fun acc arg ->
                step ();
                arg :: acc)
              fields args )
    | Function (id, supplied), _ -> call id (prepend supplied args)
    | Number _, _ -> stop ()
  and natural cell = match force cell with Number n -> n | _ -> stop ()
  and call id args =
    step ();
    if id < 0 || id >= st.global_count then stop ();
    let global = Term.global st id in
    if global.sealed then stop ();
    match global.definition with
    | Term.Function { tree = Some tree; builtin = None; _ } ->
        run id args tree [] 0 args
    | Term.Function { tree = Some _; builtin = Some builtin; _ } -> (
        let arity =
          match builtin with
          | Term.Nat_div_helper | Term.Nat_mod_helper -> 4
          | _ -> 2
        in
        let supplied = List.compare_length_with args arity in
        if supplied < 0 then Function (id, args)
        else if supplied > 0 then stop ()
        else
          let values = List.map (fun arg -> Term.VLit (natural arg)) args in
          match Naturals.builtin_nat engine st id builtin values with
          | This result -> value result
          | Null -> stop ())
    | _ -> stop ()
  and run id all tree env size args =
    step ();
    match tree with
    | Term.Body body -> eval env body args
    | Term.Bind rest -> (
        match args with
        | arg :: more -> run id all rest (arg :: env) (size + 1) more
        | [] -> Function (id, all))
    | Term.Bound (term, rest) ->
        run id all rest (delay env term :: env) (size + 1) args
    | Term.Split { slot; data; branches; _ } -> (
        let c, fields =
          match force (lookup env (size - 1 - slot)) with
          | Number n when st.nat_zero >= 0 && st.nat_suc >= 0 ->
              if Term.natural_zero n then (st.nat_zero, [])
              else (st.nat_suc, [ ready (number (Term.natural_pred n)) ])
          | Constructor (c, fields) -> (c, fields)
          | _ -> stop ()
        in
        let info = Term.constructor_info st c in
        if info.datatype <> data || info.ordinal >= Iarray.length branches then
          stop ();
        match Iarray.get branches info.ordinal with
        | Some (count, subtree) when List.compare_length_with fields count = 0
          ->
            run id all subtree (prepend fields env) (size + count) args
        | _ -> stop ())
    | Term.Copattern _ | Term.Unreachable | Term.Split_literal _ -> stop ()
  in
  match eval (original env) body [] with
  | Number n -> This (Term.VLit n)
  | Constructor (id, [])
    when indexed && (Term.constructor_info st id).fields = 0 ->
      This (Term.VCon (id, []))
  | _ -> Null
  | exception Unsupported ->
      st.depth <- depth;
      Null
  | exception exn ->
      st.depth <- depth;
      raise exn

let candidate st = function
  | [ { Term.operand_raw = Term.VLit (Term.Nat n) } ] ->
      n >= 8192 && Deferred.demand_enabled st
  | { Term.operand_raw = Term.VLit (Term.Wide_nat _) } :: _ ->
      Deferred.demand_enabled st
  | _ -> false

(* In [scan (suc n) (observe n)] forcing the whole input before the
   observer selects a position can build an unused recursive branch
   at each step. The shape only selects an evaluation strategy. *)
let reduce engine st env body =
  match (env, body) with
  | { Term.operand_raw = Term.VLit (Term.Wide_nat _) } :: _, _ ->
      attempt ~indexed:false engine st env body
  | ( [ { Term.operand_raw = Term.VLit (Term.Nat n) } ],
      Term.App
        ( Term.App (Term.Def _, Term.App (Term.Con suc, Term.Var 0)),
          Term.App (Term.Def _, Term.Var 0) ) )
    when n >= 8192 && suc = st.Term.nat_suc ->
      attempt ~indexed:true engine st env body
  | _ -> Null
