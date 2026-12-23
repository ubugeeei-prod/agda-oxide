module Clauses = Eval_clauses
module Operands = Eval_operands
module Readback = Eval_readback
module Recent = Readback.Recent

(* Quotation reads a value graph back as a term tree. Evaluation shares a
   value wherever an environment holds it, and the normal form of a copied
   signature can repeat one value millions of times. A large quotation
   therefore remembers the term of each value it has read back at a level,
   by the value's identity, and reuses that term. The result is the same
   tree with shared subterms. Nothing changes metavariable solutions while a
   quotation runs, so a reused term is the term it would read again. Reuse
   only skips work, so a quotation never takes more steps than before.
   Decision 0466 records the measurements. *)
module Quoted = struct
  type policy = Primary | Siblings | Faces

  type overflow =
    | Discard
    | Last of {
        mutable level : int;
        mutable value : Term.value;
        mutable term : Term.term;
      }
    | Rotate of Recent.t

  type t = {
    overflow : overflow;
    (* -1 marks an empty slot. *)
    mutable levels : int array;
    mutable values : Term.value array;
    mutable terms : Term.term array;
    mutable count : int;
  }

  (* Quotations below this many nodes do not build a table. *)
  let threshold = 4096
  let initial_capacity = 1024
  let max_capacity = 1 lsl 20

  (* Keep the first reads even when complex values hash alike. In a
     shared graph, successive parents can have identical hash prefixes.
     One rejected insertion keeps the just-finished child available to
     its sibling. Cubical readback can also revisit more distant terms.
     All entries belong to this one traversal. *)
  let max_probes = 8
  let overflow_buckets = 64

  let create ?(policy = Primary) () =
    let overflow =
      match policy with
      | Primary -> Discard
      | Siblings ->
          Last { level = -1; value = Term.VLit (Term.Nat 0); term = Term.Var 0 }
      | Faces -> Rotate (Recent.create ())
    in
    {
      overflow;
      levels = Array.make initial_capacity (-1);
      values = Array.make initial_capacity (Term.VLit (Term.Nat 0));
      terms = Array.make initial_capacity (Term.Var 0);
      count = 0;
    }

  (* The key reads a bounded prefix of the value. Equal keys
     need not mean the same value: lookups compare identities. *)
  let hash_key value level =
    Readback.Key.of_value value lxor (level * 0x9e37_79b9)

  (* Reopening a cubical application can rebuild a short prefix of
     fresh variables. Check the same binder, code, bare levels and
     shared tail in both tables. Never force an operand for a key. *)
  let[@inline] same table a b =
    match table.overflow with
    | Discard -> a == b
    | Last _ -> Recent.same_value a b
    | Rotate _ -> Recent.same Recent.Reopened_variables a b

  let find table ~hash value level =
    let mask = Array.length table.levels - 1 in
    let rec probe index remaining =
      if remaining = 0 then Null
      else
        let found = Array.unsafe_get table.levels index in
        if found < 0 then Null
        else if
          found = level
          && same table (Array.unsafe_get table.values index) value
        then This (Array.unsafe_get table.terms index)
        else probe ((index + 1) land mask) (remaining - 1)
    in
    match probe (hash land mask) max_probes with
    | This _ as found -> found
    | Null -> (
        match table.overflow with
        | Last x when x.level = level && Recent.same_value x.value value ->
            This x.term
        | Rotate recent when Array.length recent.levels > 0 ->
            Recent.find_matching Recent.Reopened_variables recent
              (hash land (overflow_buckets - 1))
              level value
        | _ -> Null)

  let rec add table ~hash value level term =
    let capacity = Array.length table.levels in
    if 2 * (table.count + 1) > capacity && capacity < max_capacity then (
      let levels = table.levels
      and values = table.values
      and terms = table.terms in
      table.levels <- Array.make (2 * capacity) (-1);
      table.values <- Array.make (2 * capacity) (Term.VLit (Term.Nat 0));
      table.terms <- Array.make (2 * capacity) (Term.Var 0);
      table.count <- 0;
      Array.iteri
        (fun index level ->
          if level >= 0 then
            let value = values.(index) in
            add table ~hash:(hash_key value level) value level terms.(index))
        levels);
    if 2 * (table.count + 1) <= Array.length table.levels then
      let mask = Array.length table.levels - 1 in
      let rec probe index remaining =
        if remaining = 0 then false
        else if Array.unsafe_get table.levels index < 0 then (
          Array.unsafe_set table.levels index level;
          Array.unsafe_set table.values index value;
          Array.unsafe_set table.terms index term;
          table.count <- table.count + 1;
          true)
        else probe ((index + 1) land mask) (remaining - 1)
      in
      if not (probe (hash land mask) max_probes) then
        match table.overflow with
        | Discard -> ()
        | Last x ->
            x.level <- level;
            x.value <- value;
            x.term <- term
        | Rotate recent ->
            if Array.length recent.levels = 0 then
              Recent.start ~buckets:overflow_buckets recent;
            Recent.remember recent
              (hash land (overflow_buckets - 1))
              level value term
end

type quote_table = Below_threshold of Quoted.policy | Sharing of Quoted.t
type retention = Unfold | Families | Local_families | Records | Completed

type quotation = {
  calls : retention;
  mutable remaining : int;
  mutable table : quote_table;
}

(* Both full readback and a predicate can share completed visits. The
   caller owns the table and decides which results to publish. *)
let[@inline always] share_read quotation level value (read @ local)
    (publish @ local) (hit @ local) =
  match quotation.table with
  | Below_threshold policy ->
      if quotation.remaining > 0 then
        quotation.remaining <- quotation.remaining - 1
      else quotation.table <- Sharing (Quoted.create ~policy ());
      let result = read () in
      (* A child may have started the table. *)
      (match quotation.table with
      | Sharing table -> publish table (Quoted.hash_key value level) result
      | Below_threshold _ -> ());
      result
  | Sharing table -> (
      let hash = Quoted.hash_key value level in
      match Quoted.find table ~hash value level with
      | This term -> hit term
      | Null ->
          let result = read () in
          publish table hash result;
          result)

let[@inline] cubical_read st =
  st.Term.faces.path >= 0 && st.operand_capture = None
  && not (Operands.rewriting_active st)

(* Pending metas and potential calls ignore binder tactics, matching
   their syntax walks. A match stops the
   traversal. Until then membership of this private table records
   absence only, so no syntax for the observed value is retained. *)
let readback_matches (engine : Operands.engine) st level query value =
  let quotation =
    {
      calls = Unfold;
      remaining = Quoted.threshold;
      table =
        (if cubical_read st then Below_threshold Faces
         else Below_threshold Siblings);
    }
  in
  let rec visit level value =
    match value with
    | Term.VDef (id, []) -> (
        match query with Readback.Calls member -> member id | _ -> false)
    | Term.VRigid (_, [])
    | Term.VCon (_, [])
    | Term.VLit _
    | Term.VSort
        ( Term.VOmega _ | Term.VStrict_omega _ | Term.VProposition_omega _
        | Term.VInterval_universe | Term.VLevel_universe | Term.VSize_universe
          ) ->
        false
    | _ ->
        share_read quotation level value
          (fun () -> Readback.readback_occurs engine st query visit level value)
          (fun table hash found ->
            if not found then
              Quoted.add table ~hash value level (Term.Def Term.erased))
          (fun _ -> false)
  in
  visit level value

let readback_has_meta (engine : Operands.engine) st level pending value =
  readback_matches engine st level (Readback.Pending pending) value

let readback_may_call (engine : Operands.engine) st level member value =
  readback_matches engine st level (Readback.Calls member) value

(* Leaves need no forcing, evaluation, or depth: read them back directly. *)
(* The binder of a [VPi] for a [Pi] over a context of [level] slots: its
   tactic and transport levels are scoped in the environment of [closure]. *)
let quote_binder (engine : Operands.engine) st level binder closure =
  Term.map_binder_terms
    (fun tactic ->
      Readback.quote engine st level (engine.eval st closure.Term.env tactic))
    binder

exception Escaping_argument

(* A solved instance can be a constant function returning a checked
   dictionary. Keep its closed name just as for a direct call. Any
   extra argument, projection or other body requires normal readback. *)
let completed_solution st meta spine =
  let done_ id =
    if
      id >= 0
      && id < st.Term.scope.completed_globals
      && not (Term.global st id).sealed
    then (
      Term.tick st;
      This id)
    else Null
  in
  let rec unwrap fuel term spine =
    match (term, spine) with
    | Term.Def id, [] -> done_ id
    | Term.Lam (_, inner), Term.EApp _ :: tail when fuel > 0 ->
        unwrap (fuel - 1) inner tail
    | _ -> Null
  in
  match (st.metas.(meta).solution, spine) with
  | Some (Term.VLam (_, { body; env = [] })), Term.EApp _ :: tail ->
      unwrap 31 body tail
  | Some (Term.VCall (id, [], _)), [] -> done_ id
  | _ -> Null

let rec quote_shared (engine : Operands.engine) st quotation level value =
  match value with
  | Term.VRigid (variable, _)
    when quotation.calls <> Unfold && (variable < 0 || variable >= level) ->
      raise Escaping_argument
  | Term.VRigid (variable, []) -> Term.var (level - variable - 1)
  | Term.VCon (constructor, []) when not st.Term.rewriting.constructor_heads ->
      Term.Con constructor
  | Term.VDef (id, []) -> Term.Def id
  | Term.VSort (Term.VOmega sort) -> Term.Sort (Term.Omega sort)
  | Term.VSort (Term.VStrict_omega sort) -> Term.Sort (Term.Strict_omega sort)
  | Term.VSort (Term.VProposition_omega sort) ->
      Term.Sort (Term.Proposition_omega sort)
  | Term.VSort Term.VInterval_universe -> Term.Sort Term.Interval_universe
  | Term.VSort Term.VLevel_universe -> Term.Sort Term.Level_universe
  | Term.VSort Term.VSize_universe -> Term.Sort Term.Size_universe
  | Term.VLit literal -> Term.Lit literal
  | _ ->
      share_read quotation level value
        (fun () -> read_back engine st quotation level value)
        (fun table hash term -> Quoted.add table ~hash value level term)
        Fun.id

and read_back (engine : Operands.engine) st quotation level value =
  Term.enter st;
  let term =
    match
      match value with
      | Term.VCall (id, _, result)
        when quotation.calls = Families
             || quotation.calls = Local_families
             || (quotation.calls <> Unfold && Operands.rewritten st id result)
             || quotation.calls = Completed
                && id >= 0
                && id < st.Term.scope.completed_globals ->
          value
      (* An inferred local signature can mention a solved endpoint.
         Open one solution before forcing the projected operation out
         of it. Read back every argument, with the usual escape check. *)
      | Term.VFlex (meta, _)
        when quotation.calls = Local_families && Term.meta_solved st meta -> (
          let exposed = Eval_application.expose_solution engine st value in
          match exposed with
          | Term.VCall (id, Term.EApp _ :: Term.EApp _ :: _, Term.VFlex _)
            when id >= 0
                 && id < st.scope.completed_globals
                 && not (Term.global st id).sealed ->
              exposed
          | _ -> Readback.force_for_quote engine st exposed)
      | Term.VFlex (meta, spine) when quotation.calls = Completed -> (
          match completed_solution st meta spine with
          | This id -> Term.VDef (id, [])
          | Null -> Readback.force_for_quote engine st value)
      | _ -> Readback.force_for_quote engine st value
    with
    | Term.VCall (id, spine, _) ->
        Term.tick st;
        quote_elims engine st quotation level (Term.Def id) spine
    | Term.VPending _ -> assert false
    | Term.VRigid (variable, spine) ->
        if quotation.calls <> Unfold && (variable < 0 || variable >= level) then
          raise Escaping_argument;
        quote_elims engine st quotation level
          (Term.var (level - variable - 1))
          spine
    | Term.VFlex (meta, spine) ->
        quote_elims engine st quotation level (Term.Meta meta) spine
    | Term.VDef (id, spine)
    | Term.VField_transport (id, spine)
    | Term.VBlocked (id, spine, _) ->
        quote_elims engine st quotation level (Term.Def id) spine
    | Term.VCon (constructor, fields) ->
        (* Fields are stored newest first. Read the tail first, as in
           fold_right, without retaining the evaluator in a callback. *)
        let rec apply_fields = function
          | [] -> Term.Con constructor
          | field :: rest ->
              let head = apply_fields rest in
              let value = Operands.force_operand st field in
              Term.App (head, quote_shared engine st quotation level value)
        in
        apply_fields fields
    | Term.VLam (binder, closure) ->
        Term.Lam
          ( binder,
            quote_shared engine st quotation (level + 1)
              (engine.instantiate st closure (Term.VRigid (level, []))) )
    | Term.VPi (binder, type_, closure) ->
        Term.Pi
          ( Term.map_binder_terms
              (fun tactic ->
                quote_shared engine st quotation level
                  (engine.eval st closure.Term.env tactic))
              binder,
            quote_shared engine st quotation level type_,
            quote_shared engine st quotation (level + 1)
              (engine.instantiate st closure (Term.VRigid (level, []))) )
    | Term.VSort (Term.VUniverse sort) ->
        Term.Sort (Term.Universe (quote_shared engine st quotation level sort))
    | Term.VSort (Term.VProposition sort) ->
        Term.Sort
          (Term.Proposition (quote_shared engine st quotation level sort))
    | Term.VSort (Term.VOmega sort) -> Term.Sort (Term.Omega sort)
    | Term.VSort (Term.VStrict sort) ->
        Term.Sort (Term.Strict (quote_shared engine st quotation level sort))
    | Term.VSort (Term.VStrict_omega sort) -> Term.Sort (Term.Strict_omega sort)
    | Term.VSort (Term.VProposition_omega sort) ->
        Term.Sort (Term.Proposition_omega sort)
    | Term.VSort Term.VInterval_universe -> Term.Sort Term.Interval_universe
    | Term.VSort Term.VLevel_universe -> Term.Sort Term.Level_universe
    | Term.VSort Term.VSize_universe -> Term.Sort Term.Size_universe
    | Term.VLit literal -> Term.Lit literal
    | Term.VLevel (constant, []) -> Operands.level_term constant []
    | Term.VLevel (constant, atoms) ->
        Operands.level_term constant
          (List.map
             (fun (atom, offset) ->
               (quote_shared engine st quotation level atom, offset))
             atoms)
  in
  st.Term.depth <- st.depth - 1;
  term

and quote_elims ?(receiver = false) (engine : Operands.engine) st quotation
    level head spine =
  match spine with
  | [] -> head
  | Term.EApp argument :: rest ->
      let argument = Operands.force_operand st argument in
      let fn = quote_elims engine st quotation level head rest in
      (* In [f (make x) .field] read back the actual index. Unfolding
         [make] can expose a rewrite inside its dependent fields. *)
      let argument =
        match argument with
        | Term.VCall (id, args, Term.VCon _)
          when receiver && quotation.calls = Records ->
            Term.tick st;
            Term.VDef (id, args)
        | _ -> argument
      in
      Term.App (fn, quote_shared engine st quotation level argument)
  | Term.EProj (field, projection) :: rest ->
      Term.Proj
        ( quote_elims ~receiver:true engine st quotation level head rest,
          field,
          projection )

(* The slots of one context can repeat a large value. A caller that reads
   them all in one unchanged state keeps their completed reads together. *)
type shared = { mutable reader : quotation or_null }

let shared () = { reader = Null }

let reader shared calls policy =
  let fresh () =
    { calls; remaining = Quoted.threshold; table = Below_threshold policy }
  in
  match shared with
  | None -> fresh ()
  | Some { reader = This reader } when reader.calls = calls -> reader
  | Some shared ->
      let reader = fresh () in
      shared.reader <- This reader;
      reader

let quote ?shared (engine : Operands.engine) st level value =
  let policy = if cubical_read st then Quoted.Faces else Quoted.Primary in
  quote_shared engine st (reader shared Unfold policy) level value

(* Preserve family calls used by lossy inference. In unique mode,
   split domains can also request record calls so abstraction sees
   only the supplied arguments. Inferred let types can refer to checked
   definitions by name. A discarded argument can mention a
   level outside the telescope. In that case restart ordinary readback
   without sharing entries from the speculative traversal. *)
let quote_signature ?shared ?(unique = Unfold) (engine : Operands.engine) st
    level value =
  let calls =
    if st.Term.call_inference = Term.Lossy then
      if unique = Completed && st.faces.path < 0 && st.solution_trail = None
      then Local_families
      else Families
    else if st.call_inference = Term.Unique && Operands.retains_calls st then
      unique
    else Unfold
  in
  (* Copied signatures can reopen a proof under several binders,
     even with no cubical primitives. Use the rotating overflow for
     those reads without changing which calls stay folded. *)
  let reopen =
    st.call_inference = Term.Unique
    && st.operand_capture = None
    && not (Operands.rewriting_active st)
  in
  if reopen || (calls <> Unfold && st.operand_capture = None) then (
    let depth = st.depth in
    let policy = if reopen then Quoted.Faces else Quoted.Siblings in
    try quote_shared engine st (reader shared calls policy) level value
    with Escaping_argument ->
      st.depth <- depth;
      quote engine st level value)
  else quote engine st level value

let quote_faces (engine : Operands.engine) st level value =
  quote_shared engine st
    {
      calls = Unfold;
      remaining = Quoted.threshold;
      table = Below_threshold Faces;
    }
    level value

(* A helper can quote an argument before its first continuation.
   Preserve the actual call-site syntax in fresh binding cells. Only a
   fully supplied sequence of plain binders gives this correspondence. *)
let captured_application (engine : Operands.engine) st capture env fn operand
    argument =
  let quotes = function
    | Term.App (op, _) -> Operands.captures_operand st capture op
    | _ -> false
  in
  (* Forward checked arguments only from a captured caller. A declaration
     generator can still be waiting for the result to constrain its type. *)
  let rec forwarded remaining = function
    | [] -> false
    | _ :: rest as cells ->
        remaining > 0
        && (Option.is_some (Operands.captured_binding st cells)
           || forwarded (remaining - 1) rest)
  in
  let rec leaf n = function
    | Term.Bind tree when n > 0 -> leaf (n - 1) tree
    | Term.Body (Term.App (Term.App (_, first), _) as body)
      when n = 0 && quotes first && forwarded 64 env ->
        Some body
    | _ -> None
  in
  let rec target n = function
    | Term.App (head, _) when n < 64 -> target (n + 1) head
    | Term.Def id when id >= 0 -> (
        let global = Term.global st id in
        match global.definition with
        | Term.Function { tree = Some tree; builtin = None; _ }
          when (not global.sealed) && Term.rewrite_rules_for st id = [] ->
            Option.map (fun body -> (id, body)) (leaf n tree)
        | _ -> None)
    | _ -> None
  in
  let ordinary () =
    Eval_application.eval_application engine st env fn argument []
  in
  if Operands.captures_operand st capture fn then (
    let computation = ordinary () in
    Operands.remember_operand st capture (Term.Application_operand computation)
      { Term.env; body = operand };
    computation)
  else if st.demand_depth <> 0 || Operands.rewriting_active st then ordinary ()
  else
    match target 1 fn with
    | None -> ordinary ()
    | Some (id, body) ->
        let rec bind head source value =
          let rest =
            match head with
            | Term.App (f, x) -> bind f x (engine.eval st env x)
            | _ -> []
          in
          let cells = { Term.operand_raw = value } :: rest in
          Operands.remember_operand st capture (Term.Bound_operand cells)
            { Term.env; body = source };
          cells
        in
        let cells = bind fn operand argument in
        Term.enter st;
        let result = engine.leaf_body st id body cells [] in
        st.depth <- st.depth - 1;
        result

(* A named tactic is evaluated before it receives the reflected hole.
   Its partial application retains values, not the checked arguments.
   Recover their syntax only for an unchanged spine of plain binders.
   The outermost App corresponds to the newest cell before the hole. *)
let apply_tactic ?last (engine : Operands.engine) st env source hole =
  let fn = engine.eval st env source in
  let ordinary () = engine.apply st fn hole in
  match (st.Term.operand_capture, fn) with
  | Some capture, Term.VDef (id, (_ :: _ as spine)) -> (
      (* Closed aliases can each supply a prefix of the arguments. Match the
         complete spine before recording any syntax. Only the call site
         supplies lexical cells and the optional replacement operand. *)
      let rec aligned remaining source spine tree =
        match (source, spine, tree) with
        | Term.App (head, _), Term.EApp _ :: rest, Term.Bind tree ->
            Term.tick st;
            aligned remaining head rest tree
        | Term.Def head, [], Term.Bind (Term.Body body) when head = id ->
            Some (body, [])
        | Term.Def head, _, _
          when head >= 0 && head <> id
               && (not st.globals.(head).Term.sealed)
               && Term.rewrite_rules_for st head = [] -> (
            match st.globals.(head).Term.definition with
            | Term.Function
                {
                  tree = Some (Term.Body (Term.Def _ as target));
                  builtin = None;
                  _;
                } ->
                (* A renaming adds no operands and needs no retained prefix. *)
                Term.tick st;
                aligned remaining target spine tree
            | Term.Function { tree = Some (Term.Body term); builtin = None; _ }
              when remaining > 0 -> (
                Term.tick st;
                match aligned (remaining - 1) term spine tree with
                | Some (body, prefixes) -> Some (body, term :: prefixes)
                | None -> None)
            | _ -> None)
        | _ -> None
      in
      (* A wrapper may drop or permute fixed arguments. Evaluate just the
         closed head to check where the caller's arguments start. In this
         case we have no source correspondence for the fixed prefix. *)
      let rec fixed args spine tree =
        Term.tick st;
        match (args, spine, tree) with
        | Term.EApp _ :: xs, Term.EApp _ :: ys, Term.Bind rest ->
            fixed xs ys rest
        | [], [], Term.Bind (Term.Body body) -> Some (body, [])
        | _ -> None
      in
      let rec caller source spine tree =
        Term.tick st;
        match (source, spine, tree) with
        | Term.App (head, _), Term.EApp _ :: rest, Term.Bind tree ->
            caller head rest tree
        | Term.Def head, _ :: _, _
          when head >= 0 && head <> id && not st.globals.(head).Term.sealed -> (
            match st.globals.(head).Term.definition with
            | Term.Function { tree = Some (Term.Body _); builtin = None; _ }
              -> (
                match engine.eval st [] source with
                | Term.VDef (target, args) when target = id ->
                    fixed args spine tree
                | _ -> None)
            | _ -> None)
        | _ -> None
      in
      let rec remember env last prefix i source cells =
        match (source, cells) with
        | Term.App (head, body), _ :: rest ->
            let body =
              match last with
              | Some (_, index, syntax) when i = index -> syntax
              | _ -> body
            in
            Operands.remember_operand st capture (Term.Bound_operand cells)
              { Term.env; Term.body };
            remember env last prefix (i + 1) head rest
        | Term.Def _, _ -> (
            match prefix with
            | term :: rest -> remember [] None rest 0 term cells
            | [] -> ())
        | _ -> ()
      in
      match st.globals.(id).Term.definition with
      | Term.Function { Term.tree = Some tree; Term.builtin = None; _ }
        when Term.rewrite_rules_for st id = [] -> (
          let matched =
            match (aligned 8 source spine tree, source) with
            | None, Term.App _
              when st.demand_depth = 0 && not (Operands.rewriting_active st) ->
                caller source spine tree
            | result, _ -> result
          in
          match matched with
          | None -> ordinary ()
          | Some (body, prefix) ->
              let cells =
                List.map
                  (function Term.EApp x -> x | Term.EProj _ -> assert false)
                  spine
              in
              remember env last prefix 0 source cells;
              let cells = { Term.operand_raw = hole } :: cells in
              (match last with
              | Some (body, _, _) ->
                  Operands.remember_operand st capture
                    (Term.Bound_operand cells) { Term.env; body }
              | None -> ());
              Term.enter st;
              let result = Clauses.case_body engine st body cells [] in

              st.depth <- st.depth - 1;
              result)
      | _ -> ordinary ())
  | _ -> ordinary ()
