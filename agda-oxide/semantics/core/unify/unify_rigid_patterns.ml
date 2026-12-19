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
