# 3477. Check examples of the internal decision procedure

The earlier result for `Definition.Typed.Decidable.Internal`
covered the procedure itself. Its `Examples` module also uses
the internal syntax and substitution operations. Count the
examples separately after Agda and the four evaluators checked
the same pinned module. The aggregate import still depends on
unchecked modules, including the erasure proofs. Which of those
can finish independently? See the
[measurements](../bench/history/2026_12_22_graded_internal_examples/README.md).
