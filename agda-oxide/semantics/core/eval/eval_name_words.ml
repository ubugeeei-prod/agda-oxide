module Operands = Eval_operands

(* Agda's name identifier contains a module-local counter followed by
   the module hash. Distinct constructors in one declaration share the
   second component, so their first components must differ. Use the
   declaration's constructor table, never the printable qualification. *)
let siblings st l r =
  match (l, r) with
  | Term.Defined_name x, Term.Defined_name y
    when x >= 0 && y >= 0 && x < st.Term.global_count && y < st.global_count
    -> (
      match ((Term.global st x).definition, (Term.global st y).definition) with
      | Term.Constructor a, Term.Constructor b
        when a.datatype = b.datatype && a.ordinal <> b.ordinal -> (
          match (Term.global st a.datatype).definition with
          | Term.Datatype { defined = true; constructors; _ } ->
              let member i id =
                i >= 0 && i < Array.length constructors && constructors.(i) = id
              in
              member a.ordinal x && member b.ordinal y
          | _ -> false)
      | _ -> false)
  | _ -> false

(* Keep both words opaque and leave all other comparisons undecided. *)
let name_word_equality (engine : Operands.engine) st x y =
  let force arg = engine.force st (Operands.force_operand st arg) in
  match (force x, force y) with
  | ( Term.VDef (a, [ Term.EProj (i, f); Term.EApp p ]),
      Term.VDef (b, [ Term.EProj (j, g); Term.EApp q ]) )
    when a >= 0 && a = b && i = j
         && (i = 0 || i = 1)
         && (Term.global st a).definition = Term.Primitive Term.Name_to_words
         && Term.rewrite_rules_for st a = [] -> (
      match (force p, force q) with
      | Term.VLit (Term.Name u), Term.VLit (Term.Name v) ->
          if Term.compare_names u v = 0 then This true
          else if i = 0 && f = g && siblings st u v then This false
          else Null
      | _ -> Null)
  | _ -> Null

let same_name_word engine st x y =
  match name_word_equality engine st x y with
  | This true -> true
  | This false | Null -> false

(* A function that no rewrite rule or module boundary changes. *)
let active st id =
  id >= 0 && id < st.Term.global_count
  && (not st.globals.(id).Term.sealed)
  && Term.rewrite_rules_for st id = []

(* Whether [prefix] awaits one more argument, on which its function splits
   only to match [refl] and return it. *)
let preserves_refl st refl prefix =
  let rec split arity i = function
    | Term.Bind rest when i <= arity ->
        Term.tick st;
        split arity (i + 1) rest
    | Term.Split
        {
          slot;
          data;
          branches = [: Some (0, Term.Body (Term.Con result)) :];
          _;
        }
      when i = arity + 1 && slot = arity && result = refl ->
        (Term.constructor_info st refl).datatype = data
    | _ -> false
  in
  let rec count n = function
    | Term.App (term, _) ->
        Term.tick st;
        count (n + 1) term
    | Term.Def head when active st head -> (
        match (Term.global st head).definition with
        | Term.Function { tree = Some tree; builtin = None; _ } ->
            split n 0 tree
        | _ -> false)
    | _ -> false
  in
  count 0 prefix

(* Whether [fn] at zero twice returns [refl], and at two successors maps its
   result for the predecessors through a function that preserves [refl].
   [zero] and [suc] are its branches on the first argument. *)
let reflexive_on_diagonal st refl fn data zero suc =
  (* Each successor pushes its field and an alias. With the witness
     in slot zero the two predecessor aliases are four and one. *)
  let step = function
    | Term.App
        ( prefix,
          Term.App
            ( Term.App (Term.App (Term.Def call, Term.Var 4), Term.Var 1),
              Term.Var 0 ) ) ->
        call = fn && preserves_refl st refl prefix
    | _ -> false
  in
  match (zero, suc) with
  | ( Term.Bind
        (Term.Split
          {
            slot = 1;
            data = a;
            branches = [: Some (0, Term.Bind (Term.Body (Term.Con base))); _ :];
            _;
          }),
      Term.Bind
        (Term.Split
          {
            slot = 3;
            data = b;
            branches =
              [:
                _; Some (1, Term.Bound (Term.Var 0, Term.Bind (Term.Body body)));
              :];
            _;
          }) ) ->
      a = data && b = data && base = refl && step body
  | _ -> false

(* Whether [x] and [y] are the numbers of the words [left] and [right], and
   all four are the same word of one name. *)
let same_word_numbers (engine : Operands.engine) st left right x y =
  let force arg = engine.force st (Operands.force_operand st arg) in
  match (force x, force y) with
  | Term.VBlocked (a, [ Term.EApp u ], _), Term.VBlocked (b, [ Term.EApp v ], _)
    ->
      a = b && active st a
      && (Term.global st a).definition
         = Term.Primitive (Term.Word_operation Term.Word_to_nat)
      && same_name_word engine st u v
      && same_name_word engine st u { Term.operand_raw = left }
      && same_name_word engine st v { Term.operand_raw = right }
  | _ -> false

(* A private name word cannot be converted to a concrete numeral. For a
   repeated word, prove the result of a checked two-argument recursion
   by inspecting its diagonal branches. *)
let repeated_word_proof (engine : Operands.engine) st refl left right fn x y =
  active st fn && active st refl && st.nat_zero >= 0 && st.nat_suc >= 0
  && (not (Operands.rewriting_active st))
  &&
  match (Term.global st fn).definition with
  | Term.Function
      {
        builtin = None;
        tree =
          Some
            (Term.Bind
              (Term.Split
                {
                  slot = 0;
                  data;
                  branches =
                    [: Some (0, zero); Some (1, Term.Bound (Term.Var 0, suc)) :];
                  _;
                }));
        _;
      } ->
      let z = Term.constructor_info st st.nat_zero
      and s = Term.constructor_info st st.nat_suc in
      z.datatype = data && s.datatype = data && z.ordinal = 0 && s.ordinal = 1
      && reflexive_on_diagonal st refl fn data zero suc
      && same_word_numbers engine st left right x y
  | _ -> false
