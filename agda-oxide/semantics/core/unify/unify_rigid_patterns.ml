(* A rewrite rule can discard an argument whose metavariable would
   otherwise need pruning. A clash of opaque heads on a unary path
   survives every instantiation. Keep all other cases conservative. *)
let rigid_application st head spine =
  let opaque id =
    id >= 0
    && (Term.global st id).Term.definition = Term.Axiom
    && Term.rewrite_rules_for st id = []
  in
  let rec clash patterns spine =
    Term.tick st;
    match (patterns, spine) with
    | [ Term.Rewrite_application (expected, nested) ], [ Term.EApp operand ]
      when opaque expected -> (
        match Eval.force st (Eval.force_operand st operand) with
        | Term.VDef (actual, arguments) when opaque actual ->
            actual <> expected || clash nested arguments
        | _ -> false)
    | _ -> false
  in
  List.for_all
    (fun rule -> clash rule.Term.patterns spine)
    (Term.rewrite_rules_for st head)

let rigid_constructor st id =
  let info = Term.datatype_info st (Term.constructor_info st id).datatype in
  (not info.record) && Term.rewrite_rules_for st id = []

(* A rigid call that splits an eta pair retains its argument. If the
   first field is already in scope, the dependency on an extra local
   can only come from the second field. Follow a nested pair under the
   same conditions, retaining the ordinary occurs and assignment checks. *)
let rigid_pair st value id fields (allowed @ local) =
  let rec relevant skip ty =
    Term.tick st;
    match ty with
    | Term.Pi (_, _, body) when skip > 0 -> relevant (skip - 1) body
    | Term.Pi (a, _, Term.Pi (b, _, _)) ->
        not (a.irrelevant || a.erased || b.irrelevant || b.erased)
    | _ -> false
  in
  let visible head =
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
  in
  let force arg = Eval.force st (Eval.force_operand st arg) in
  match (value, fields) with
  | Term.VBlocked (head, [ Term.EApp operand ], blocker), [ second; first ]
    when blocker = Term.rigid && head >= 0
         && st.Term.operand_capture = None
         && (not (Eval.rewriting_active st))
         && visible head -> (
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
      && relevant constructor.parameters (Term.global st id).type_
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
