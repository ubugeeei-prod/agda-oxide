# Preserve function transport levels through inference

Cubical.Homotopy.Connected exposed three separate failures. Each
reproduces with just Agda's builtins.

* At line 205 a map infers its codomain from a function under a
  lambda. The domain and codomain levels of that function can still
  mention the extra variable through unsolved hidden arguments.
  Dropping both levels immediately prevents homogeneous composition
  from computing pointwise. When renaming the levels escapes scope
  and a separate applied level meta can still be solved, let ordinary
  constraint retry run after the type obligations. The structural
  fallback from [0999](0999_open_transport_levels.md) remains for
  rigidly unavailable evidence. No out-of-scope level is installed.
* At line 358 nested path induction returns a function with hidden
  binders. A partially applied base can still take implicit arguments,
  just like the bare name in [1048](1048_truncation.md). Check the
  motive first for such applications when an applied meta stands for
  the base type and the expected explicit function leads to a hidden
  binder. Check the complete base against that result.
* At line 633 the level of the codomain of an arrow comes from the
  hidden parameters of a pushout. Preserve a pending level only for
  an unfrozen meta with the identity substitution over the outer
  context. During generalization it must belong to the current
  signature. Bound the spine by the depth limit and charge its scan.
  Keep the pending-arrow adjustment from
  [1001](1001_nested_arrow_levels.md). An application to a new Pi
  input cannot enter this evidence.

The [transport tests](../../agda-oxide/semantics/elab/driver/elab_test.ml)
reject a missing composition, a hole and either omitted transport.
The [motive tests](../../agda-oxide/semantics/elab/expressions/heads_test.ml)
reject a reversed path and a base supplied with the wrong argument.
See the [replay and cost comparison](../bench/history/2026_12_14_connected/README.md).
Can more dependent function types recover their levels once the
extra parameter is proven absent from the solution?
