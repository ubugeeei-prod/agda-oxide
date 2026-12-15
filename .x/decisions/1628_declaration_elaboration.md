# Keep recursive declaration checking in one driver

The declaration elaborator and its tests had 2,191 and 1,921 lines.
Keep the recursive dispatch, scopes and continuations in `Declarations`.
Pass `declare_one` to the ordered traversal so that the traversal can
group clauses, defer syntax and retry inferred local definitions without
owning the recursive dispatcher. The anonymous declaration callback stays
local. The other modules own keyword block checks, module applications
and exports, and pattern lambda capture analysis.

The original library had an inferred interface. With pinned OxCaml,
printing the signature of `include Declarations` before and after the
split gives the same 30 values in the same order with identical types.
The largest implementation is 580 lines. Retire both migration ceilings.

Keep one native test executable. The 57 named examples and both
differential suites produce byte-identical ordered progress. The
differentials still compare 3,000 mutual blocks and 3,000 sealed blocks
against their pinned Agda 2.8.0 verdicts and check both source digests.
An extra run with seed 1628 produces identical sources and checker
verdicts on 64 inputs per generator across the two native builds.

Move the existing safe Agda examples and lemmas beside their respective
operations. Re-export their names from `declarations.agda` and install
all five sources. Upstream Agda 2.8.0 double-checks the imports. All four
`ag2o` evaluation modes check the same 99 definitions across the five
files. These proofs concern the examples and models. The executable
comparisons exercise the elaborator.

[Native measurements](../bench/history/2026_12_15_declaration_elaboration/README.md)
