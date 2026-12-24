module NameWords = Eval_name_words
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

let eager_prefix = 64

let rec successors st count tail =
  if count = 0 then tail
  else
    Term.VCon
      ( st.Term.nat_suc,
        [ { Term.operand_raw = successors st (count - 1) tail } ] )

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
          match NameWords.name_word_equality engine st x y with
          | Null -> Null
          | This equal -> boolean equal)
      (* Give small numerals their usual constructor form at once. Beyond
         that prefix, retain a saturated call until a consumer needs the
         next constructor. Rigid tails cannot later become literals. *)
      | ( Term.VLit ((Term.Nat _ | Term.Wide_nat _) as count),
          (Term.VRigid _ as tail) )
        when builtin = Term.Nat_plus && left_addition st id -> (
          match count with
          | Term.Nat count when count <= eager_prefix ->
              This (successors st count tail)
          | _ -> This (offset id count tail))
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
