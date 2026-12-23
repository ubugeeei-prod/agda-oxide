# Keep checked calls through sparse pattern aliases

In agda-unimath's Pisano periods, one equation relates a retained
call to a solved alias of a smaller pattern. Forcing the call first
expands a well-ordering proof. Renaming its image then pays for
the expansion again when comparing the solution.

Try a completed pending call with five to 32 operands outside Cubical
and rewriting in unique mode. Open the alias once. Solve only a fresh,
unfrozen, unkept meta applied to a nonempty proper subset of the
current variables. Invert the pattern and rename all arguments under
that inverse. Inner calls share the existing 8,192-node limit. An
occurrence, an escape or a failed inversion leaves the equation to
ordinary conversion. No call argument is solved by inversion.

If the alias already exposes the same function, compare the arguments
in their original order. A read may use a read-only inspection. A miss
still compares images. The original equation remains available for
postponement.

The new test failed on the previous implementation because the call
was forced. Both orientations now leave the reduct pending. A reference
outside the pattern or to the meta itself still forces the image. All
four evaluators check the solution and reject a different result in
the 445-case unification suite.

The reference check moved from 177:9 to 190:11. Both builds exhausted
the default step budget. Can pruning avoid unfolding a large input
unless a rigid occurrence justifies dropping it? Leave this file out
of the checked count.

See the [control measurements](../bench/history/2026_12_23_pending_pattern_calls/README.md).
