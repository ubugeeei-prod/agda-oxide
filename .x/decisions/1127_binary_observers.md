# Observe the result of a binary comparison

The equality and greater-than examples in Cubical.Data.Fast.Int.Order
compare −4,294,967,296 with itself and with −4,295,967,296.
After [common descent](1125_common_descent.md), eager evaluation
still enters ≤ᵇ-∸-+-cancel while computing a proof that the final
comparison discards. The recursion exceeds the depth limit.

Follow the checked case trees of the producer and its observer when
both receive the same two variables. Use actual values for input
splits and both decisions of a nested comparison. Read a constructor
only when the selected leaf determines it independently of its fields.
A second observer can change the constructor while wrapping a proof.
Recognize function application there by the exact saturated tree for
`f x`. A solved overloaded name must reduce syntactically to a constant
constructor or its eta expansion after stripping its context binders.
No name in the library participates in recognition.

Require a closed nullary result in a datatype without parameters or
indices. Only that result escapes. An open split, a demanded field,
a sealed definition or any other unrecognized tree falls back to
normal evaluation. Disable this path during rewriting, operand capture
and retained calls. Charge the traversal against the existing budget
and limit each path to 48 tree nodes.

The [source tests](../../agda-oxide/semantics/elab/driver/elab_test.ml)
check both comparison outcomes at 80,000 where 8f94c0ff exhausted
the default budget. They also check a demanded payload at 50.
Agda 2.8.0 and Ag2O reject a wrong tag, a wrong payload, an open
comparison claimed to be true and a supposed application operator
that ignores its argument. Can the same demand analysis apply to
more general case trees without adding work to blocked comparisons?

[ConstructorObservation.agrees](../../agda-oxide/semantics/core/eval/eval.agda)
proves by induction that observing a tree of decisions and constructor
maps preserves the final tag even when the field type depends on it.
The model assumes the selected branch and map. Recognition of that
shape in OxCaml remains a separate obligation. Agda 2.8.0 with
`--double-check` and all four Ag2O modes checked the specification.

See the [paired measurements](../bench/history/2026_12_13_fast_comparisons/README.md).
