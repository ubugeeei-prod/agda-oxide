(* Whether the two fields of a constructor are relevant arguments. *)
let rec relevant_fields st parameters type_ =
  Term.tick st;
  match type_ with
  | Term.Pi (_, _, body) when parameters > 0 ->
      relevant_fields st (parameters - 1) body
  | Term.Pi (a, _, Term.Pi (b, _, _)) ->
      not (a.irrelevant || a.erased || b.irrelevant || b.erased)
  | _ -> false

(* A visible function by cases on one relevant argument, whose result is an
   ordinary datatype. *)
let splits_argument st head =
  match Term.global st head with
  | {
   Term.sealed = false;
   definition = Term.Function { tree = Some _; builtin = None; _ };
   type_ = Term.Pi (b, _, Term.Def result);
   _;
  }
    when result >= 0 -> (
      (not (b.irrelevant || b.erased))
      &&
      match Term.global st result with
      | { Term.sealed = false; definition = Term.Datatype data; _ } ->
          data.defined && not data.record
      | _ -> false)
  | _ -> false

(* The projection lookup in [restrict_datatype_arguments] identifies
   the field. Require both its remaining arguments to be relevant and
   its result to be a universe, even when the record has eta. *)
let binary_family st id =
  let rec telescope fuel = function
    | Term.Pi (a, _, Term.Pi (b, _, Term.Sort (Term.Universe _))) ->
        not (a.irrelevant || a.erased || b.irrelevant || b.erased)
    | Term.Pi (_, _, body) when fuel > 0 ->
        Term.tick st;
        telescope (fuel - 1) body
    | _ -> false
  in
  let field = Term.global st id in
  (not field.sealed) && telescope 32 field.type_

(* The visible constructor of a pair with eta and two relevant fields. *)
let relevant_pair st id =
  let constructor = Term.constructor_info st id in
  let info = Term.datatype_info st constructor.datatype in
  info.defined && info.record && info.eta && info.indices = 0
  && info.parameters = constructor.parameters
  && constructor.fields = 2
  && Array.length info.projections = 2
  && Array.length info.constructors = 1
  && info.constructors.(0) = id
  && (not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1))
  && (not
        ((Term.global st id).sealed
       || (Term.global st constructor.datatype).sealed))
  && Term.rewrite_rules_for st id = []
  && relevant_fields st constructor.parameters (Term.global st id).type_

(* A rigid call that splits an eta pair retains its argument. If the
   first field is already in scope, the dependency on an extra local
   can only come from the second field. Follow a nested pair under the
   same conditions, retaining the ordinary occurs and assignment checks. *)
let rigid_pair ~projected st value id fields (allowed @ local) =
  let force arg = Eval.force st (Eval.force_operand st arg) in
  let retained = function
    | Term.VBlocked (head, [ Term.EApp operand ], blocker)
      when blocker = Term.rigid && head >= 0 && splits_argument st head ->
        Some operand
    | Term.VRigid (head, [ Term.EApp operand; Term.EApp _; Term.EProj (_, p) ])
      when projected && allowed head && st.Term.faces.path < 0
           && binary_family st p ->
        Some operand
    | _ -> None
  in
  match (retained value, fields) with
  | Some operand, [ second; first ]
    when st.Term.operand_capture = None && not (Eval.rewriting_active st) -> (
      relevant_pair st id
      && (match force operand with
         | Term.VCon (root, [ _; _ ]) -> root = id
         | _ -> false)
      && (match force first with
         | Term.VRigid (slot, []) -> allowed slot
         | Term.VLit (Term.Nat _) | Term.VCon (_, []) -> true
         | _ -> false)
      &&
      match force second with
      | Term.VFlex _ -> true
      | Term.VCon (nested, [ _; _ ]) -> nested = id
      | _ -> false)
  | _ -> false

(* The record with eta and two relevant fields whose first projection is
   [first]. *)
let eta_pair projection st first =
  match projection first with
  | Some (data, 0) when Term.eta_record st data ->
      let info = Term.datatype_info st data in
      if
        info.Term.defined
        && Array.length info.projections = 2
        && info.projections.(0) = first
        && not (Term.irrelevant_field info 0 || Term.irrelevant_field info 1)
      then Some info
      else None
  | _ -> None

let rigid_constructor st id =
  let info = Term.datatype_info st (Term.constructor_info st id).datatype in
  (not info.record) && Term.rewrite_rules_for st id = []

(* Whether [id] is a visible constructor of an ordinary datatype, fully
   applied to relevant fields. *)
let relevant_constructor st id fields =
  let constructor = Term.constructor_info st id in
  let rec check parameters fields type_ =
    Term.tick st;
    match (type_, fields) with
    | _, [] -> true
    | Term.Pi (_, _, body), _ when parameters > 0 ->
        check (parameters - 1) fields body
    | Term.Pi (b, _, body), _ :: rest ->
        (not (b.erased || b.irrelevant)) && check 0 rest body
    | _ -> false
  in
  constructor.parameters <= 32
  && constructor.fields <= 8
  && List.compare_length_with fields constructor.fields = 0
  && (not (Term.global st id).Term.sealed)
  && (not (Term.global st constructor.datatype).Term.sealed)
  && (Term.datatype_info st constructor.datatype).defined
  && rigid_constructor st id
  && check constructor.parameters fields (Term.global st id).type_

(* If one side of an eta pair is copied, the other can be extended
   by a constructor over the original sibling. Require an ordinary
   indexed extension with rigid indices and a fully applied payload.
   Assignment still inverts the complete spine and both equations retry. *)
let paired_fields st level first second x y =
  let force op = Eval.force st (Eval.force_operand st op) in
  let plain op =
    match force op with
    | Term.VRigid (i, []) -> i >= 0 && i < level
    | _ -> false
  in
  match (x, y) with
  | Term.VRigid (_, []), Term.VRigid (_, []) -> true
  | ( Term.VRigid (source, [ Term.EProj (0, p) ]),
      Term.VCon (id, ([ payload; receiver; index ] as fields)) )
    when source >= 0 && source < level && p = first
         && st.Term.operand_capture = None
         && (not (Eval.rewriting_active st))
         && relevant_constructor st id fields -> (
      match (force receiver, force payload) with
      | Term.VRigid (slot, [ Term.EProj (1, q) ]), Term.VCon (nested, args)
        when source = slot && q = second && args <> [] ->
          plain index
          && relevant_constructor st nested args
          && List.for_all plain args
      | _ -> false)
  | _ -> false

(* [?m p.fst p.snd.fst p.snd.snd = wrap p]. Rebuild just the
   receiver of this unary constructor. The ordinary pattern inverse
   must account for the entire spine, including any earlier arguments. *)
let nested_pair projection st level spine wrapper arg =
  match (spine, arg.Term.operand_raw) with
  | ( Term.EApp last :: Term.EApp middle :: Term.EApp first :: _,
      Term.VRigid (x, []) )
    when x >= 0 && x < level
         && st.Term.operand_capture = None
         && not (Eval.rewriting_active st) -> (
      match (first.operand_raw, middle.operand_raw, last.operand_raw) with
      | ( Term.VRigid (a, [ Term.EProj (0, fst) ]),
          Term.VRigid (b, [ Term.EProj (0, inner); Term.EProj (1, snd) ]),
          Term.VRigid (c, [ Term.EProj (1, other); Term.EProj (1, tail) ]) )
        when a = x && b = x && c = x && snd = tail
             && (Term.constructor_info st wrapper).fields = 1 -> (
          match (eta_pair projection st fst, eta_pair projection st inner) with
          | Some outer, Some nested
            when outer.projections.(1) = snd && nested.projections.(1) = other
            ->
              let make info a b =
                {
                  Term.operand_raw =
                    Term.VCon (info.Term.constructors.(0), [ b; a ]);
                }
              in
              let expanded = make outer first (make nested middle last) in
              Some (Term.VCon (wrapper, [ expanded ]))
          | _ -> None)
      | _ -> None)
  | _ -> None
