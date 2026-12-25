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
[Naming the fields](#name-the-fields-of-a-finished-call) of such a call recovers
it in one common case.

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

## Name the fields of a finished call

`MetricSpaces/DedekindReals` of TypeTopology compares a pair of two unknown fields
with a finished call whose result is a pair of a large function and its proof.
Conversion opened the call and copied its image into both fields. Every later
comparison then repeated that proof, and the module ran out of steps.

`name_fields` in
[`unify_pair_solutions.ml`](../../agda-oxide/semantics/core/unify/unify_pair_solutions.ml)
solves the fields as the projections of the call, by its name. It needs

- lossy inference, a finished and unsealed call, and an eta record without
  irrelevant fields;
- a different unsolved metavariable for every field, each applied to a pattern
  that covers the arguments of the call;
- an image too large to copy: more than 8,192 nodes or steps for some field.

The size limit matters. A named field has to run the call again when it is
compared. Without the limit `pisano-periods` in agda-unimath, `Parameterized` in
agda-categories and `Algebra/Ring/Base` in Cubical ran out of steps. The specification
shows that the projections rebuild the call.

A read-only comparison has to start again before it may solve. Ask for that only after
every field turned out to be unknown. Asking for each record that met a call took
`Ordinals/Omega` in TypeTopology from under 60 million steps to over 100 million.
