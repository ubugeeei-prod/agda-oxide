# Rank specialized global function eliminators

The [carrier universe argument](2651_function_carrier_overlap.md)
depends on the matched function type, independent of the origin of
the candidate. In Cubical Mini's propositional truncation the
specialized eliminator is global. Track pending carrier joins when
the search includes an overridable candidate even without a local.
Keep every condition on the equations and the final commit.

A reduced Box eliminator now checks, matching Agda 2.8.0. Removing
the overlap annotation or returning a box in place of its contents
still fails in both checkers. The pinned propositional truncation base
and decidability modules passed in all four modes. The controls used
144 KiB and 720 KiB more peak resident memory respectively.

See the [control measurements](../bench/history/2026_12_19_global_function_overlap/README.md).
