# Refine a nested eta field from an earlier sibling

`Definition.LogicalRelation.Properties.Quotient` matches on equality
between `p .snd .fst` and `p .fst` after an irrefutable lambda pattern.
The two terms are projections of one context slot. The existing
projection refinement for two different slots leaves that equation
undecided.

In a flexible eta record, use the earlier outer field to refine the
first field of a later outer field that is itself an eta record. Check
the exact projection identifiers, the projected types, the equation
domain, and the run-time usability of the replacement. The earlier
field precedes the target in the telescope, so it cannot depend on it.
Reuse the usual field replacement and context renewal for both
records. The remaining fields stay neutral projections and can be
checked at their refined types.

Pinned Agda 2.8.0 with `--double-check` accepts the isolated equality
match and the dependent witness with its reduction law. Agda and Ag2O
reject the incorrect motive, the reflexive and cyclic matches under
`--without-K`, and the version that needs a nested no-eta record.
The original Quotient file advances past the `refl` match to an
unsolved implicit argument at the following application.

[Paired process timings](../bench/history/2026_12_15_nested_eta_siblings/README.md)
