# 2917. Preserve the arguments of local reflection holes

A fresh hole from `checkType unknown` in an extended context has a
spine of variables with their original visibility. The lambda that
later uses the hole may reconstruct those same binders. Keep the
original context and annotation. Require the same outer context,
rigid extensions with matching modalities and convertible domains
closed over their prefixes, and an exact reflected spine.

Check operations under `extendContext` in the enclosing strict mode.
Pending obligations still prevent `noConstraints` from returning.
The focused tests passed 641 cases including changed spines, mismatched
types and an unsolved domain. How should this work for a reordered
telescope? See the
[measurements](../bench/history/2026_12_21_extended_holes/README.md).
