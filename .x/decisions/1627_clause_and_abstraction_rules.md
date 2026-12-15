# 1627. Separate branch compilation from row checking

The 2,913-line clause compiler combined the choice of split, branch
construction and checking the final row. Keep split selection and own
context scheduling in `clauses.ml`. Give each phase a named operation.

- `clauses_refinement` normalises rows, assigns field names and checks
  repeated variables after refinement.
- `clauses_proof_elimination` checks whether the split is allowed and
  constructs the refined indices and boundary constraints. It owns the
  exceptions for blocked and undecided splits. Preserve their identity
  through exception aliases.
- `clauses_branches` introduces arguments and constructs literal and
  constructor branches. Pass the existing recursive compiler explicitly
  so that postponed index splits retain the same order and flag.
- `clauses_reachable_rows` checks dot patterns, reuses checked leaves
  and checks the selected right-hand side and path boundaries.

In `abstraction_terms`, keep free-level collection, shifted equality,
replacement and releveling independent of the helper telescope. The
outer module still restores the checking context on every exit. No new
callback is stored in a problem, session or case tree.

Keep the case-tree model, coverage proofs and substitution lemmas in
the same directory and re-export the declarations through the original
roots. The proof of decreasing split size uses the same branch model as
the order examples. The literal and mixed coverage models share a
sibling. These specifications do not refine the executable compiler.

## Verification

- All 173 cases in the clauses, abstraction, relevance, auxiliary and
  copattern suites passed. Both renamed clause suites are byte-identical.
  The abstraction cases still register in the original order.
- Agda 2.8.0 checked eight modules with ignored interfaces and
  `--safe --without-K`. Agda Oxide also checked all eight roots separately
  in reference, cached, native and projection modes.
- For each of 25 with-clause inputs the four-mode comparison preserved
  successful declaration and step counts or exact diagnostics. All eight
  relevance controls returned `Resource` just below their first complete
  budget, including the four typing failures.
- [Replaying the original proofs](../bench/history/2026_12_15_clause_rules/README.md)
  preserved all step counts and resource boundaries. The longest new
  implementation is 644 lines. Remove the three migration allowances.
