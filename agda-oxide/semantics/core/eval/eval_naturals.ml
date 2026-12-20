module Operands = Eval_operands

(* A checked NATPLUS can recurse on either argument. Only the presentation
   splitting on its first argument exposes successors of a literal prefix
   independently of the second argument. *)
let left_addition st id =
  st.Term.nat_suc >= 0 && id >= 0 && id < st.global_count
  &&
  match st.globals.(id).Term.definition with
  | Term.Function
      {
        Term.builtin = Some Term.Nat_plus;
        Term.tree =
          Some
            (Term.Bind
              ( Term.Split { slot = 0; _ }
              | Term.Bind (Term.Split { slot = 0; _ }) ));
        _;
      } ->
      Term.rewrite_rules_for st id = []
  | _ -> false

let offset id count tail =
  if Term.natural_zero count then tail
  else
    Term.VDef
      ( id,
        [
          Term.EApp { Term.operand_raw = tail };
          Term.EApp { Term.operand_raw = Term.VLit count };
        ] )

(* If f 0 (suc m) p returns a constructor and f (suc n) (suc m) p
   tail-calls f n m with any third argument, then f n m p returns the
   same constructor whenever n < m. The proof argument is never observed.
   Require the checked case tree, including both predecessor aliases. *)
let descending_result st id =
  let successor data slot = function
    | Term.Bind
        (Term.Split
          {
            slot = position;
            data = head;
            branches =
              [:
                _; Some (1, Term.Bound (Term.Var 0, Term.Bind (Term.Body body)));
              :];
            _;
          })
      when position = slot && head = data ->
        This body
    | _ -> Null
  in
  if id < 0 || st.Term.nat_zero < 0 || st.nat_suc < 0 then -1
  else
    match st.globals.(id).Term.definition with
    | Term.Function
        {
          Term.builtin = None;
          Term.tree =
            Some
              (Term.Bind
                (Term.Split
                  {
                    slot = 0;
                    data;
                    branches =
                      [:
                        Some (0, at_zero);
                        Some (1, Term.Bound (Term.Var 0, at_suc));
                      :];
                    _;
                  }));
          _;
        }
      when (not st.globals.(id).Term.sealed)
           && (Term.constructor_info st st.nat_zero).Term.datatype = data
           && (Term.constructor_info st st.nat_zero).Term.ordinal = 0
           && (Term.constructor_info st st.nat_suc).Term.datatype = data
           && (Term.constructor_info st st.nat_suc).Term.ordinal = 1 -> (
        (* Both successors bind a field and its alias. In the recursive
           branch the last binder is the unused accumulator, so the two
           predecessors are four and one slots away. *)
        match (successor data 1 at_zero, successor data 3 at_suc) with
        | ( This (Term.Con result),
            This
              (Term.App
                (Term.App (Term.App (Term.Def fn, Term.Var 4), Term.Var 1), _))
          )
          when fn = id ->
            result
        | _ -> -1)
    | _ -> -1

(* The checked function first binds both arguments and splits on the
   second, then the first. Both successors contribute one field and its
   alias. In the recursive leaf the two predecessors therefore occupy
   slots zero and two. Check the original tree as well as the current
   leaf before reducing the entire common successor prefix. *)
let diagonal_leaf st id body =
  let successor data slot = function
    | Term.Split
        {
          slot = selected;
          data = owner;
          branches = [: _; Some (1, Term.Bound (Term.Var 0, next)) :];
          _;
        }
      when selected = slot && owner = data ->
        This next
    | _ -> Null
  in
  if
    st.Term.nat_zero < 0 || st.nat_suc < 0
    || st.call_inference <> Term.Unique
    || st.operand_capture <> None
    || Operands.rewriting_active st
    || st.globals.(id).Term.sealed
  then false
  else
    match st.globals.(id).Term.definition with
    | Term.Function
        {
          Term.tree = Some (Term.Bind (Term.Bind next));
          Term.builtin = None;
          _;
        } -> (
        let zero = Term.constructor_info st st.nat_zero in
        let suc = Term.constructor_info st st.nat_suc in
        zero.Term.ordinal = 0 && suc.Term.ordinal = 1
        && zero.datatype = suc.datatype
        &&
        match successor zero.datatype 1 next with
        | This inner -> (
            match successor zero.datatype 0 inner with
            | This (Term.Body leaf) -> leaf == body
            | _ -> false)
        | Null -> false)
    | _ -> false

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

(* A private name word cannot be converted to a concrete numeral. For a
   repeated word, prove the result of a checked two-argument recursion
   by inspecting its diagonal branches. The zero branch must return
   refl. The successor branch must map the recursive proof through a
   function that itself pattern matches on refl and returns refl. *)
let repeated_word_proof (engine : Operands.engine) st refl left right fn x y =
  let active id =
    id >= 0 && id < st.Term.global_count
    && (not st.globals.(id).Term.sealed)
    && Term.rewrite_rules_for st id = []
  in
  let preserves_refl prefix =
    let rec count n = function
      | Term.App (term, _) ->
          Term.tick st;
          count (n + 1) term
      | Term.Def head when active head -> (
          let rec split i = function
            | Term.Bind rest when i <= n ->
                Term.tick st;
                split (i + 1) rest
            | Term.Split
                {
                  slot;
                  data;
                  branches = [: Some (0, Term.Body (Term.Con result)) :];
                  _;
                }
              when i = n + 1 && slot = n && result = refl ->
                (Term.constructor_info st refl).datatype = data
            | _ -> false
          in
          match (Term.global st head).definition with
          | Term.Function { tree = Some tree; builtin = None; _ } ->
              split 0 tree
          | _ -> false)
      | _ -> false
    in
    count 0 prefix
  in
  (* Each successor pushes its field and an alias. With the witness
     in slot zero the two predecessor aliases are four and one. *)
  let step = function
    | Term.App
        ( prefix,
          Term.App
            ( Term.App (Term.App (Term.Def call, Term.Var 4), Term.Var 1),
              Term.Var 0 ) ) ->
        call = fn && preserves_refl prefix
    | _ -> false
  in
  let diagonal data zero suc =
    match (zero, suc) with
    | ( Term.Bind
          (Term.Split
            {
              slot = 1;
              data = a;
              branches =
                [: Some (0, Term.Bind (Term.Body (Term.Con base))); _ :];
              _;
            }),
        Term.Bind
          (Term.Split
            {
              slot = 3;
              data = b;
              branches =
                [:
                  _;
                  Some (1, Term.Bound (Term.Var 0, Term.Bind (Term.Body body)));
                :];
              _;
            }) ) ->
        a = data && b = data && base = refl && step body
    | _ -> false
  in
  let same () =
    let force arg = engine.force st (Operands.force_operand st arg) in
    match (force x, force y) with
    | ( Term.VBlocked (a, [ Term.EApp u ], _),
        Term.VBlocked (b, [ Term.EApp v ], _) ) ->
        a = b && active a
        && (Term.global st a).definition
           = Term.Primitive (Term.Word_operation Term.Word_to_nat)
        && same_name_word engine st u v
        && same_name_word engine st u { Term.operand_raw = left }
        && same_name_word engine st v { Term.operand_raw = right }
    | _ -> false
  in
  active fn && active refl && st.nat_zero >= 0 && st.nat_suc >= 0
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
      && diagonal data zero suc && same ()
  | _ -> false

let builtin_nat (engine : Operands.engine) st id builtin arguments =
  let boolean value =
    if st.Term.bool_true < 0 || st.bool_false < 0 then Null
    else This (Term.VCon ((if value then st.bool_true else st.bool_false), []))
  in
  match (builtin, arguments) with
  | ( ( Term.Nat_plus | Term.Nat_minus | Term.Nat_times | Term.Nat_equal
      | Term.Nat_less ),
      [ left; right ] ) -> (
      match (engine.force st left, engine.force st right) with
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as left),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as right) ) -> (
          match builtin with
          | Term.Nat_plus -> This (Term.VLit (Term.natural_add left right))
          | Term.Nat_minus -> This (Term.VLit (Term.natural_sub left right))
          | Term.Nat_times -> This (Term.VLit (Term.natural_mul left right))
          | Term.Nat_equal -> boolean (Term.equal_literals left right)
          | Term.Nat_less -> boolean (Term.compare_literals left right < 0)
          | Term.Nat_div_helper | Term.Nat_mod_helper -> Null)
      | ( Term.VBlocked (a, [ Term.EApp x ], _),
          Term.VBlocked (b, [ Term.EApp y ], _) )
        when builtin = Term.Nat_equal && a >= 0 && a = b
             && (Term.global st a).definition
                = Term.Primitive (Term.Word_operation Term.Word_to_nat)
             && Term.rewrite_rules_for st a = [] -> (
          match name_word_equality engine st x y with
          | Null -> Null
          | This equal -> boolean equal)
      (* Keep small numerals in their usual constructor form. Beyond the
         eager prefix, retain a saturated call until a consumer needs the
         next constructor. Rigid tails cannot later become literals. *)
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as count),
          (Term.VRigid _ as tail) )
        when builtin = Term.Nat_plus
             && Term.compare_literals count (Term.Nat 64) > 0
             && left_addition st id ->
          This (offset id count tail)
      | _ -> Null)
  | (Term.Nat_div_helper | Term.Nat_mod_helper), [ k; m; n; j ] -> (
      match
        ( engine.force st k,
          engine.force st m,
          engine.force st n,
          engine.force st j )
      with
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as k),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as m),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as n),
          Term.VLit ((Term.Nat _ | Term.Wide_nat _) as j) ) ->
          let result =
            if Term.compare_literals n j > 0 then
              let remaining = Term.natural_pred (Term.natural_sub n j) in
              let quotient, remainder = Term.natural_div_mod remaining m in
              if builtin = Term.Nat_div_helper then
                Term.natural_add k (Term.natural_add quotient (Term.Nat 1))
              else remainder
            else if builtin = Term.Nat_div_helper then k
            else Term.natural_add k n
          in
          This (Term.VLit result)
      | _ -> Null)
  | _ -> Null

(* When a with-function only observes a constructor, computing each
   discarded field can normalize a proof proportional to a large literal.
   Trace checked binary calls to a point, then read the selected branch.
   No partial constructor or placeholder field escapes this traversal. *)
and observe_binary_call (engine : Operands.engine) st observer producer x y =
  let module Tag = Operands.Constructor_tag in
  (* The third argument is the result of the with-expression. Prefix
     bindings can reconstruct patterns but cannot select a branch. *)
  let observe fn =
    let rec skip n = function
      | Term.Bound ((Term.Var _ | Term.App (Term.Con _, Term.Var _)), t)
        when n > 0 ->
          Term.tick st;
          skip (n - 1) t
      | Term.Split { slot = 2; data; branches; _ } ->
          ignore (Tag.ordinary st data);
          (data, branches)
      | _ -> raise Tag.Unknown
    in
    match Tag.root st fn with
    | Term.Bind (Term.Bind (Term.Bind t)) -> skip 16 t
    | _ -> raise Tag.Unknown
  in
  let rec walk depth result env size args t =
    if depth = 0 then raise Tag.Unknown;
    Term.tick st;
    let next = walk (depth - 1) result in
    match (t, args) with
    | Term.Bind t, a :: rest ->
        next ({ Term.operand_raw = a } :: env) (size + 1) rest t
    | Term.Bound (Term.Var i, t), _ ->
        next (Term.lookup env i :: env) (size + 1) args t
    | Term.Split { slot; data; branches; _ }, _ -> (
        match engine.force st (Operands.read_cell st env (size - 1 - slot)) with
        | Term.VCon (c, fields)
          when (Term.constructor_info st c).Term.datatype = data
               && (not (Term.global st data).Term.sealed)
               && not (Term.global st c).Term.sealed -> (
            match
              Iarray.get branches (Term.constructor_info st c).Term.ordinal
            with
            | Some (n, t)
              when n = (Term.constructor_info st c).Term.fields
                   && n <= 8
                   && List.compare_length_with fields n = 0 ->
                next (Operands.push_fields fields env) (size + n) args t
            | _ -> raise Tag.Unknown)
        | _ -> raise Tag.Unknown)
    | Term.Body (Term.App (Term.Con c, _)), []
      when (Term.constructor_info st c).Term.datatype = result
           && (Term.constructor_info st c).Term.fields = 1
           && not (Term.global st c).Term.sealed ->
        c
    (* A nested observer can change the tag while wrapping the proof. *)
    | ( Term.Body
          (Term.App
            ( Term.App (Term.App (Term.Def map, Term.Var _), Term.Var _),
              Term.App (Term.App (Term.Def fn, Term.Var a), Term.Var b) )),
        [] ) ->
        let data, branches = observe map in
        let c =
          walk (depth - 1) data [] 0
            [ Operands.read_cell st env a; Operands.read_cell st env b ]
            (Tag.root st fn)
        in
        Tag.select ~through_apply:true st data branches c 0 result
    (* Preserve the evaluation order of two explicit decisions. Both
       are real values. A blocked decision leaves normal reduction in charge. *)
    | ( Term.Body
          (Term.App
            ( Term.App
                ( Term.App (Term.App (Term.Def fn, Term.Var a), Term.Var b),
                  (Term.App (Term.App (Term.Def _, Term.Var _), Term.Var _) as l)
                ),
              (Term.App (Term.App (Term.Def _, Term.Var _), Term.Var _) as r) )),
        [] ) ->
        let right = engine.eval st env r in
        let left = engine.eval st env l in
        next [] 0
          [
            Operands.read_cell st env a;
            Operands.read_cell st env b;
            left;
            right;
          ]
          (Tag.root st fn)
    | _ -> raise Tag.Unknown
  in
  try
    let data, branches = observe observer in
    match Tag.target st 3 (Term.global st observer).Term.type_ with
    | Term.Def d ->
        let output = Tag.ordinary st d in
        Tag.require (output.Term.parameters = 0 && output.indices = 0);
        let c = walk 48 data [] 0 [ x; y ] (Tag.root st producer) in
        let result = Tag.select st data branches c 0 d in
        Tag.require ((Term.constructor_info st result).Term.fields = 0);
        This (engine.eval st [] (Term.Con result))
    | _ -> Null
  with Tag.Unknown -> Null
