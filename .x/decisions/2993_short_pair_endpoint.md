# 2993. Refine an index in the first tail of a dependent pair

Solving a variable by a projection can create a cycle when the type
of the pair depends on that variable. For a bare variable opposite
`.snd .fst`, use the same endpoint preference as for longer tails.
When the variable is fixed or occurs through the pair's type, try
rebuilding the pair with that variable in the index field. Retain
the projection identity, modality, domain, occurs and usability
checks. Two-step constructor matches keep their nested solver.

The shorter case now works in either orientation. Can the same
refinement handle the other introduction rules without more splits? See the
[measurements](../bench/history/2026_12_21_short_pair_endpoint/README.md).
