# 1603. Supply local imports to both proof control checkers

The standalone control harness originally passed only one module to each
checker. After pattern alignment and argument examples moved apart, both
the native harness and the upstream oracle stopped on a missing
patterns_arguments module. CI 49503856758 and local replays reproduced
the missing input before the first diagnostic comparison.

List the local imports per root in Proof_control. The upstream oracle
copies those sources unchanged beside the edited root in a fresh directory.
The native harness supplies exactly those names to the in-memory loader,
leaving builtins to the existing resolver. Include the files in the Dune
sandbox. New imports of control roots need entries in both inventories.

Move the independent Quantities proofs to context_quantities.agda, retaining
the public module in context.agda. This exercises a second control root
whose tests depend on a sibling. Context shrinks from 688 to 532 lines.

Agda 2.8.0 accepted all six unchanged roots and rejected all sixteen
mutations with the expected first error. The 17 native cases passed with
the four evaluators, preserving checks for diagnostic kind, source, line
and reason. All three mutation helper tests passed.
