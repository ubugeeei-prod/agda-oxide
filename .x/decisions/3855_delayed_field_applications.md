# Cubical types delay functions taken from records

`Cubical.Categories.Instances.CommRings` used up its steps in two places. A type
applied the function inside `≡≃CatIso`, a whole structure equivalence, although
nothing read the result. Reading transport lines back then opened the same
structure once for every field that it moved.

These rules hold in cubical modules with `--lossy-unification`:

- **Delayed application:** when a projection takes more arguments than its
  record, the evaluator selects the function and delays its application. The
  delayed call has the name of the selected function, not of the projection.
- **Inference:** `Eval.resolve_call` computes a delayed call before unification
  compares it. Inference reads the image of a call to choose what to solve. With
  the image still delayed, `Poly1-1Poly` left an implicit argument unsolved.
- **Line calls:** results found while reading a line back carry no call names.
  They have their own table, `Retained.Lines`, and hold until a retraction.
- **Keys:** one function occurs with thousands of arguments here, so a hash of
  the arguments chooses the bucket. The hash only selects candidates.
  `Calls.matches` still compares them exactly.
- **Matching:** calls of one function with equal arguments match without
  comparing their images. Inside a line, a call also matches its image.

`LineCalls` and `DelayedField` in `eval_retained.agda` model the two reuses.

Rejected variants:

- Keeping cheap calls (32 steps instead of 16,384) in the ordinary table made
  `Poly0-A` run out of steps.
- Choosing the bucket by the callee alone does not let `CommRings` finish.
- Delaying every plain function call broke inference in `ZAction`.

[Measurements](../bench/history/2026_12_24_delayed_fields/README.md).
