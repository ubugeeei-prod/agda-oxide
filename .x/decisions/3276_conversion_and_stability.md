# 3276. Verify algorithmic conversion and its stability

Check the conversion and stability modules after the termination
change. Their consumer `Definition.Conversion.EqRelInstance` still
stops at the equality pattern on line 166. Can its projected field
be refined before all constructor parameters have been inferred? See the
[measurements](../bench/history/2026_12_21_conversion_and_stability/README.md).
