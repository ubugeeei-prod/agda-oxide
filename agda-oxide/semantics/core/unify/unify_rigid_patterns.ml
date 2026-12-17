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
