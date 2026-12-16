# 2276. Infer arguments under matching blocked projections

In Cubical.Algebra.Group.ZAction, the local integer lemma returns
a dependent pair. Its witness is `lem _ _ .fst` and the evidence
uses `lem _ _ .snd`. Comparing the evidence types exposes an equality
between two first projections. Projection drops a retained call.
A blocked match still records the function and every elimination,
including the projection.

In lossy mode use that information only for two checked calls to
the same function ending in the same field, with at least one
metavariable blocker. Leave capture, rewriting and projection-like
functions out. Reuse the retained-call trial. It checks the complete
spines in order, respects unused arguments and checks the images
without solving after assignments. Failure or a remaining delay
rolls back the trial. This choice of arguments need not be unique.

Retaining all projected calls instead broke the visible eta helper
test and pushed Exact and IntMod over budget. Requiring the second
blocker to be a variable left the two uncertain calls in Zed unsolved.
A call already reduced to a concrete pair can still lose its origin.
Can that case be recovered without retaining every field access?

The [control measurements](../bench/history/2026_12_16_stuck_projections/README.md)
cover the smaller reproducer and existing Cubical roots. Agda 2.8.0
and all four modes accepted both directions and the inferred second
projection. They rejected strict inference, conflicting arguments,
a wrong proof, mismatched fields and an unused hole. Projection,
clause head, injectivity and trial specifications passed Agda
double-check and all four local modes. The 3,054 core, elaboration
and upstream fixture cases passed before integration with 2275.
After integrating 2275, all 3,057 cases passed, the controls agreed
again, and ZAction reached the same later diagnostic.
