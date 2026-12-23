module Operands = Eval_operands

(* A table key for a value. Values that [Recent.same] identifies have equal
   keys, and forcing a suspended call does not change one. Reading the head,
   the first arguments and the first captures of a closure tells apart most
   values that a readback visits, so a key costs a few loads and no call into
   the runtime. *)
module Key = struct
  let width = 4
  let[@inline always] mix key part = (key lxor part * 0x1e37_79b9_7f4a_7c15) + 1

  let[@inline always] settle key =
    let key = key lxor (key lsr 29) in
    key lxor (key lsr 47)

  let[@zero_alloc strict] literal key = function
    | Term.Nat n | Term.Character n | Term.Metavariable n -> mix key n
    | Term.Word { high; low } -> mix (mix key high) low
    | Term.Text (text, start) ->
        let length = String.length text in
        let key = mix (mix key start) length in
        if length = 0 then key
        else mix key ((Char.code text.[0] lsl 8) lor Char.code text.[length - 1])
    | Term.Float x -> mix key (Int64.to_int (Int64.bits_of_float x))
    | Term.Wide_nat _ | Term.Name _ -> mix key 1

  let[@zero_alloc strict] rec term depth key = function
    | Term.Var i -> mix key ((i lsl 4) lor 1)
    | Term.Def i -> mix key ((i lsl 4) lor 2)
    | Term.Con i -> mix key ((i lsl 4) lor 3)
    | Term.Meta i -> mix key ((i lsl 4) lor 4)
    | Term.Lam (_, body) ->
        let key = mix key 5 in
        if depth = 0 then key else term (depth - 1) key body
    | Term.Pi (_, domain, body) ->
        let key = mix key 6 in
        if depth = 0 then key
        else term (depth - 1) (term (depth - 1) key domain) body
    | Term.App (fn, argument) ->
        let key = mix key 7 in
        if depth = 0 then key
        else term (depth - 1) (term (depth - 1) key argument) fn
    | Term.Proj (record, field, _) ->
        let key = mix key ((field lsl 4) lor 8) in
        if depth = 0 then key else term (depth - 1) key record
    | Term.Sort _ -> mix key 9
    | Term.Lit l -> literal (mix key 10) l

  let[@zero_alloc strict] rec value depth key = function
    | Term.VRigid (i, args) ->
        spine depth width (mix key ((i lsl 4) lor 1)) args
    | Term.VFlex (i, args) -> spine depth width (mix key ((i lsl 4) lor 2)) args
    | Term.VDef (i, args) -> spine depth width (mix key ((i lsl 4) lor 3)) args
    | Term.VBlocked (i, args, _) ->
        spine depth width (mix key ((i lsl 4) lor 4)) args
    | Term.VCall (i, args, _) ->
        spine depth width (mix key ((i lsl 4) lor 5)) args
    | Term.VField_transport (i, args) ->
        spine depth width (mix key ((i lsl 4) lor 6)) args
    | Term.VPending { callee; _ } -> mix key ((callee lsl 4) lor 7)
    | Term.VCon (i, fields) ->
        cells depth width (mix key ((i lsl 4) lor 8)) fields
    | Term.VLam (_, closure) ->
        let key = term 3 (mix key 9) closure.body in
        cells depth width key closure.env
    | Term.VPi (_, domain, closure) ->
        let key = term 3 (mix key 10) closure.body in
        let key = if depth = 0 then key else value (depth - 1) key domain in
        cells depth width key closure.env
    | Term.VSort
        (Term.VUniverse level | Term.VProposition level | Term.VStrict level)
      when depth > 0 ->
        value (depth - 1) (mix key 11) level
    | Term.VSort _ -> mix key 11
    | Term.VLit l -> literal (mix key 12) l
    | Term.VLevel (constant, atoms) -> (
        let key = mix key ((constant lsl 4) lor 13) in
        match atoms with
        | (atom, offset) :: _ when depth > 0 ->
            value (depth - 1) (mix key offset) atom
        | _ -> key)

  and[@zero_alloc strict] spine depth width key args =
    if depth = 0 || width = 0 then key
    else
      match args with
      | [] -> mix key 14
      | Term.EApp argument :: rest ->
          spine depth (width - 1)
            (value (depth - 1) key argument.Term.operand_raw)
            rest
      | Term.EProj (field, _) :: rest ->
          spine depth (width - 1) (mix key ((field lsl 4) lor 15)) rest

  and[@zero_alloc strict] cells depth width key fields =
    if depth = 0 || width = 0 then key
    else
      match fields with
      | [] -> mix key 14
      | field :: rest ->
          cells depth (width - 1)
            (value (depth - 1) key field.Term.operand_raw)
            rest

  (* Values built around one another repeat the same shallow shape. Follow
     their newest arguments a little further, to where they differ. *)
  let[@zero_alloc strict] rec chain steps key v =
    if steps = 0 then key
    else
      match v with
      | Term.VRigid (_, Term.EApp inner :: _)
      | Term.VFlex (_, Term.EApp inner :: _)
      | Term.VDef (_, Term.EApp inner :: _)
      | Term.VBlocked (_, Term.EApp inner :: _, _)
      | Term.VCall (_, Term.EApp inner :: _, _)
      | Term.VCon (_, inner :: _) ->
          let inner = inner.Term.operand_raw in
          chain (steps - 1) (value 0 key inner) inner
      | _ -> key

  let[@zero_alloc strict] of_value v = settle (chain 8 (value 2 0 v) v)
end

(* Projected lines can repeatedly unfold the same closure under the same
   binder depth. Keep only completed reads within one quotation. The most
   recent entries replace older ones even when the structural hashes agree. *)
module Recent = struct
  let threshold = 4096
  let buckets = 1024
  let ways = 8

  type t = {
    (* A full-context solution additionally checks scope and occurrences.
       Ordinary readback has no forbidden meta. *)
    solution : int;
    mutable remaining : int;
    mutable cursors : int array;
    mutable levels : int array;
    mutable values : Term.value array;
    mutable terms : Term.term array;
  }

  let create ?(solution = -1) () =
    {
      solution;
      remaining = threshold;
      cursors = [||];
      levels = [||];
      values = [||];
      terms = [||];
    }

  let start ?(buckets = buckets) table =
    table.cursors <- Array.make buckets 0;
    table.levels <- Array.make (buckets * ways) (-1);
    table.values <- Array.make (buckets * ways) (Term.VLit (Term.Nat 0));
    table.terms <- Array.make (buckets * ways) (Term.Var 0)

  let bucket level value = Key.of_value value lxor level land (buckets - 1)

  type captures = Same_environment | Reopened_variables

  (* Opening the same nested lambdas twice can rebuild a prefix of
     fresh variables above a shared environment. Compare at most eight
     bare levels. A different tail or any elimination needs a fresh read.
     So does an unevaluated cell, which is not a bare level: the cells stay
     unobserved, and the fresh read computes the same result. *)
  let[@zero_alloc strict] rec same_variables remaining left right =
    left == right
    || remaining > 0
       &&
       match (left, right) with
       | ( { Term.operand_raw = Term.VRigid (i, []) } :: xs,
           { Term.operand_raw = Term.VRigid (j, []) } :: ys ) ->
           i >= 0 && i = j && same_variables (remaining - 1) xs ys
       | _ -> false

  (* Sparse solutions, lossy transport lines and cubical readback can
     reopen an application under a fresh prefix of bare levels. Require
     the original binder, code and shared remainder of the environment.
     A variable body itself may cost less to open than a charged hit. *)
  let[@zero_alloc strict] same captures x y =
    x == y
    ||
    match (x, y) with
    | Term.VLam (a, c), Term.VLam (b, d) ->
        a == b && c.Term.body == d.Term.body
        && (c.env == d.env
           ||
           match (captures, c.body) with
           | Reopened_variables, Term.App _ -> same_variables 8 c.env d.env
           | _ -> false)
    | _ -> false

  let same_value x y = same Same_environment x y

  let[@zero_alloc] rec search captures table level value slot remaining =
    if remaining = 0 || table.levels.(slot) < 0 then Null
    else if
      table.levels.(slot) = level && same captures table.values.(slot) value
    then This table.terms.(slot)
    else search captures table level value (slot + 1) (remaining - 1)

  let[@zero_alloc] find_matching captures table bucket level value =
    search captures table level value (bucket * ways) ways

  let find table bucket level value =
    find_matching Same_environment table bucket level value

  let remember table bucket level value term =
    let cursor = table.cursors.(bucket) in
    let slot = (bucket * ways) + cursor in
    table.cursors.(bucket) <- (cursor + 1) mod ways;
    table.levels.(slot) <- level;
    table.values.(slot) <- value;
    table.terms.(slot) <- term

  (* The caller owns one read-only traversal and its budget. If the
     first long branch starts the table, publish its ancestors too,
     but only as each of them finishes. *)
  let[@inline] read table level value ~captures ~(hit @ local) (visit @ local) =
    match value with
    | Term.VRigid (_, []) | Term.VLit _ | Term.VDef (_, []) | Term.VCon (_, [])
      ->
        visit ()
    | _ when table.remaining > 0 ->
        table.remaining <- table.remaining - 1;
        let term = visit () in
        if Array.length table.levels > 0 then
          remember table (bucket level value) level value term;
        term
    | _ -> (
        if Array.length table.levels = 0 then start table;
        let slot = bucket level value in
        match find_matching captures table slot level value with
        | This term ->
            hit ();
            term
        | Null ->
            let term = visit () in
            remember table slot level value term;
            term)
end

type readback_query =
  | Parent of int
  | Pending of (int -> bool)
  | Calls of (int -> bool)

(* A full context can keep earlier definitions in the syntax of a
   handler. Its target must be younger than the completed prefix. *)
let can_close_handler st meta =
  meta >= 0 && st.Term.faces.path >= 0
  && st.call_inference = Term.Unique
  && st.operand_capture = None
  && (not (Operands.rewriting_active st))
  && st.scope.completed_globals > 0
  && Term.meta_birth st meta >= st.scope.completed_metas

let handler_body = function
  | Term.Lam (_, Term.Lam (_, Term.Lam (_, Term.App _))) -> true
  | _ -> false

(* A rigidly blocked call can take a handler which computes a large
   equality under its binders. Rebase its syntax instead of normalizing
   the proof. Only earlier definitions, bare variables and small
   constructor images can survive. Inline solved lambdas in their own
   empty environment. *)
let close_handler st meta level binder (closure : Term.closure) =
  let exception Unsupported in
  let before = st.Term.scope.completed_globals in
  let remaining = ref 768 in
  let visit () =
    if !remaining = 0 then raise Unsupported;
    decr remaining;
    Term.tick st
  in
  (* A quotient may inject a pair of points. Constructor fields are
     stored in reverse order. Pay for every node of the image. The
     enclosing visit already pays for its root. *)
  let rec image fuel depth = function
    | Term.VRigid (x, []) when x >= 0 && x < level ->
        Term.var (depth + level - 1 - x)
    | Term.VCon (id, [ x ]) when fuel > 0 && id >= 0 && id < before ->
        visit ();
        visit ();
        Term.App (Term.Con id, image (fuel - 1) depth x.operand_raw)
    | Term.VCon (id, [ y; x ]) when fuel > 0 && id >= 0 && id < before ->
        visit ();
        visit ();
        visit ();
        visit ();
        let x = image (fuel - 1) depth x.operand_raw in
        Term.App
          (Term.App (Term.Con id, x), image (fuel - 1) depth y.operand_raw)
    | _ -> raise Unsupported
  in
  let rec copy fuel captures depth term =
    if fuel = 0 then raise Unsupported;
    visit ();
    let fuel = fuel - 1 in
    match term with
    | Term.Var i when i >= 0 && i < depth -> term
    | Term.Var i when captures && i >= depth && i - depth < 32 -> (
        match List.nth_opt closure.env (i - depth) with
        | Some cell -> image 2 depth cell.operand_raw
        | _ -> raise Unsupported)
    | Term.Lit (Term.Nat _) -> term
    | (Term.Def i | Term.Con i) when i >= 0 && i < before -> term
    | Term.Proj (record, i, p) when p >= 0 && p < before ->
        Term.Proj (copy fuel captures depth record, i, p)
    | Term.App (f, x) ->
        Term.App (copy fuel captures depth f, copy fuel captures depth x)
    | Term.Meta m when m >= 0 && m < Term.meta_count st && m <> meta -> (
        match st.metas.(m).solution with
        | Some (Term.VLam (p, { env = []; body })) ->
            copy fuel false 0 (Term.Lam (p, body))
        | _ -> raise Unsupported)
    | Term.Lam (p, body) when p.tactic = None ->
        (* Inherited levels describe the original Pi's telescope. *)
        let p =
          match p.transport_levels with
          | Term.Open_levels _ ->
              { p with transport_levels = Term.Unknown_levels }
          | _ -> p
        in
        Term.Lam (p, copy fuel captures (depth + 1) body)
    | _ -> raise Unsupported
  in
  try This (copy 64 true 0 (Term.Lam (binder, closure.body)))
  with Unsupported -> Null

(* A transported function alone can be read back from its source spine.
   A projection after its applications observes the returned record. Expose
   the field before quoting it even when more arguments follow it. *)
let rec field_result st = function
  | Term.EProj _ :: [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ] ->
      false
  | Term.EProj _ :: _ -> true
  | Term.EApp _ :: rest ->
      Term.tick st;
      field_result st rest
  | [] -> raise (Term.Internal "malformed transported field")

(* Keep the unevaluated literal prefix for readback. Constructor
   consumers use [force] and expose one successor at a time. *)
and force_for_quote (engine : Operands.engine) st = function
  | Term.VCall (id, [], Term.VPending _)
    when Operands.returns_recursive_field st id ->
      (* The closed constructor tail already has a finite name.
         Demanding the constructor still uses [force]. *)
      Term.tick st;
      Term.VDef (id, [])
  | Term.VField_transport (_, spine) as value when field_result st spine ->
      engine.force st value
  | (Term.VField_transport _ | Term.VDef _) as value -> value
  | value -> engine.force st value

and quote (engine : Operands.engine) st level value =
  quote_part engine st None level value

(* Test the same occurrence as [free_in 0 (quote st (parent + 1) value)].
   Quotation shifts the index under binders, but the parent's rigid
   level stays fixed. Include the terms on Pi binders as [free_in] does. *)
and mentions_parent (engine : Operands.engine) st parent value =
  if st.Term.operand_capture = None && not (Operands.rewriting_active st) then
    let query = Parent parent in
    let rec visit level value =
      readback_occurs engine st query visit level value
    in
    visit (parent + 1) value
  else Term.free_in 0 (quote engine st (parent + 1) value)

and readback_occurs (engine : Operands.engine) st query visit level value =
  Term.enter st;
  let occurs value = visit level value in
  let argument = function
    | Term.EApp arg ->
        let arg = Operands.force_operand st arg in
        occurs arg
    | Term.EProj _ -> false
  in
  let body closure =
    visit (level + 1) (engine.instantiate st closure (Term.VRigid (level, [])))
  in
  let found =
    match force_for_quote engine st value with
    | Term.VCall _ | Term.VPending _ -> assert false
    | Term.VRigid (i, spine) ->
        (match query with
        | Parent parent -> i = parent
        | Pending _ | Calls _ -> false)
        || List.exists argument spine
    | Term.VFlex (id, spine) ->
        (match query with
        | Pending p -> p id
        | Parent _ -> false
        | Calls _ -> true)
        || List.exists argument spine
    | Term.VDef (id, spine)
    | Term.VField_transport (id, spine)
    | Term.VBlocked (id, spine, _) ->
        (match query with Calls member -> member id | _ -> false)
        || List.exists argument spine
    | Term.VCon (_, fields) ->
        List.exists
          (fun field ->
            let field = Operands.force_operand st field in
            occurs field)
          fields
    | Term.VLam (_, closure) -> body closure
    | Term.VPi (binder, domain, closure) ->
        (match query with
        | Parent _ ->
            Term.binder_uses
              (fun term -> occurs (engine.eval st closure.Term.env term))
              binder
        | Pending _ | Calls _ -> false)
        || occurs domain || body closure
    | Term.VSort (Term.VUniverse v | Term.VProposition v | Term.VStrict v) ->
        occurs v
    | Term.VLevel (_, atoms) -> List.exists (fun (atom, _) -> occurs atom) atoms
    | Term.VSort
        ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
          )
    | Term.VLit _ ->
        false
  in
  st.Term.depth <- st.depth - 1;
  found

(* A transport line quotes the image of every call. Do not construct
   inference spines for calls made while opening its binders. Keep lossy
   reduction rules active and isolate this read from reusable openings
   and split observations, which can outlive quotation. *)
and quote_line (engine : Operands.engine) st level value =
  if st.Term.operand_capture <> None || Operands.rewriting_active st then
    quote engine st level value
  else
    let table = Some (Recent.create ()) in
    if st.call_inference <> Term.Lossy || st.scope.reading_line then
      quote_part engine st table level value
    else (
      st.scope.reading_line <- true;
      match quote_part engine st table level value with
      | result ->
          st.scope.reading_line <- false;
          result
      | exception error ->
          st.scope.reading_line <- false;
          raise error)

and quote_part (engine : Operands.engine) st recent level value =
  Term.enter st;
  let term =
    match recent with
    | None -> quote_node engine st recent level value
    | Some table ->
        let captures =
          if st.scope.reading_line then Recent.Reopened_variables
          else Recent.Same_environment
        in
        Recent.read table level value ~captures
          ~hit:(fun () -> ())
          (fun () -> quote_node engine st recent level value)
  in
  st.Term.depth <- st.depth - 1;
  term

and quote_node (engine : Operands.engine) st recent level value =
  match force_for_quote engine st value with
  | Term.VCall _ | Term.VPending _ -> assert false
  | Term.VRigid (variable, _)
    when (variable < 0 || variable >= level)
         &&
         match recent with
         | Some table -> table.Recent.solution >= 0
         | None -> false ->
      raise Exit
  | Term.VFlex (meta, _)
    when match recent with
         | Some table -> table.Recent.solution = meta
         | None -> false ->
      raise Exit
  | Term.VRigid (variable, spine) ->
      quote_spine engine st recent level (Term.var (level - variable - 1)) spine
  | Term.VFlex (meta, spine) ->
      quote_spine engine st recent level (Term.Meta meta) spine
  | Term.VBlocked
      ( id,
        (Term.EApp { operand_raw = Term.VLam (q, y) as right }
         :: Term.EApp { operand_raw = Term.VLam (p, x) as left }
         :: rest as spine),
        blocker )
    when blocker = Term.rigid && handler_body y.body && handler_body x.body -> (
      (* A binary quotient recursor can supply both path handlers
         inside another solution. Read the prefix first, then rebase
         each handler independently. An unsupported capture still needs
         the ordinary scope and occurrence checks. *)
      match recent with
      | Some table when can_close_handler st table.Recent.solution ->
          let head = quote_spine engine st recent level (Term.Def id) rest in
          let read value binder closure =
            match close_handler st table.solution level binder closure with
            | This code -> code
            | Null -> quote_part engine st recent level value
          in
          let left = read left p x in
          Term.App (Term.App (head, left), read right q y)
      | _ -> quote_spine engine st recent level (Term.Def id) spine)
  | Term.VDef (id, spine)
  | Term.VField_transport (id, spine)
  | Term.VBlocked (id, spine, _) ->
      quote_spine engine st recent level (Term.Def id) spine
  | Term.VCon (constructor, fields) ->
      List.fold_right
        (fun field head ->
          let field = Operands.force_operand st field in
          Term.App (head, quote_part engine st recent level field))
        fields (Term.Con constructor)
  | Term.VLam (binder, closure) ->
      Term.Lam
        ( binder,
          quote_part engine st recent (level + 1)
            (engine.instantiate st closure (Term.VRigid (level, []))) )
  | Term.VPi (binder, type_, closure) ->
      Term.Pi
        ( Term.map_binder_terms
            (fun tactic ->
              quote_part engine st recent level
                (engine.eval st closure.Term.env tactic))
            binder,
          quote_part engine st recent level type_,
          quote_part engine st recent (level + 1)
            (engine.instantiate st closure (Term.VRigid (level, []))) )
  | Term.VSort (Term.VUniverse sort) ->
      Term.Sort (Term.Universe (quote_part engine st recent level sort))
  | Term.VSort (Term.VProposition sort) ->
      Term.Sort (Term.Proposition (quote_part engine st recent level sort))
  | Term.VSort (Term.VOmega sort) -> Term.Sort (Term.Omega sort)
  | Term.VSort (Term.VStrict sort) ->
      Term.Sort (Term.Strict (quote_part engine st recent level sort))
  | Term.VSort (Term.VStrict_omega sort) -> Term.Sort (Term.Strict_omega sort)
  | Term.VSort (Term.VProposition_omega sort) ->
      Term.Sort (Term.Proposition_omega sort)
  | Term.VSort Term.VInterval_universe -> Term.Sort Term.Interval_universe
  | Term.VSort Term.VLevel_universe -> Term.Sort Term.Level_universe
  | Term.VSort Term.VSize_universe -> Term.Sort Term.Size_universe
  | Term.VLit literal -> Term.Lit literal
  | Term.VLevel (constant, atoms) ->
      Operands.level_term constant
        (List.map
           (fun (atom, offset) ->
             (quote_part engine st recent level atom, offset))
           atoms)

and quote_spine (engine : Operands.engine) st recent level head spine =
  match spine with
  | [] -> head
  | Term.EApp argument :: rest ->
      let argument = Operands.force_operand st argument in
      let fn = quote_spine engine st recent level head rest in
      Term.App (fn, quote_part engine st recent level argument)
  | Term.EProj (field, projection) :: rest ->
      Term.Proj (quote_spine engine st recent level head rest, field, projection)

(* In ordinary code, keep the bounded unfolding of the renamer for
   rigid calls unless the spine itself already repeats a blocked proof.
   The proof may be repeated together with its parameter. Inspect only
   the newest eight eliminations, without forcing operands. *)
let[@zero_alloc] rec repeated_blocked remaining = function
  | Term.EApp { Term.operand_raw = Term.VBlocked _ as x }
    :: Term.EApp { Term.operand_raw = y }
    :: Term.EApp { Term.operand_raw = z }
    :: Term.EApp { Term.operand_raw = w }
    :: _
    when remaining >= 4 && x == z && y == w ->
      true
  | Term.EApp { Term.operand_raw = Term.VBlocked _ as x }
    :: Term.EApp { Term.operand_raw = y }
    :: _
    when x == y ->
      true
  | _ :: tail when remaining > 2 -> repeated_blocked (remaining - 1) tail
  | _ -> false

(* A left-associated operation in the second field of a pair can
   repeat its entire prefix in implicit arguments. Inspect the last
   two applications without forcing either operand. *)
let[@zero_alloc] nested_operation = function
  | Term.VCall
      ( head,
        Term.EApp _ :: Term.EApp { operand_raw = Term.VCall (inner, _, _) } :: _,
        _ ) ->
      head = inner
  | _ -> false

(* For the identity substitution, a well-scoped readback without the
   target meta is already the solution body. On either failed check let
   ordinary renaming distinguish a rigid cycle, a flexible occurrence and
   optional transport levels. Only this read owns any completed subterms. *)
let quote_full_solution (engine : Operands.engine) st meta level value =
  match value with
  | Term.VCon _
  | Term.VDef (_, _ :: _)
  | Term.VBlocked (_, Term.EApp _ :: _, _)
    when (st.Term.faces.path >= 0
         (* A long stuck application can duplicate whole proof trees
            while renaming its arguments even without interval terms.
            Bound the lookahead and keep short calls on the usual path. *)
         ||
         match value with
         | Term.VCon (_, [ second; _ ]) when st.call_inference = Term.Unique ->
             nested_operation second.operand_raw
         | Term.VBlocked (_, spine, blocker)
           when st.call_inference = Term.Unique ->
             List.compare_length_with spine 8 >= 0
             && (blocker >= 0 || repeated_blocked 8 spine)
         | _ -> false)
         && st.operand_capture = None
         && st.call_inference <> Term.Lossy
         && not (Operands.rewriting_active st) -> (
      let depth = st.depth in
      try
        This
          (quote_part engine st
             (Some (Recent.create ~solution:meta ()))
             level value)
      with Exit ->
        st.depth <- depth;
        Null)
  | _ -> Null
