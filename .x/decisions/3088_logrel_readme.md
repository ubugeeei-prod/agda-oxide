# 3088. Check the Logrel-MLTT README imports

The README imports Completeness and Typed.Decidable directly. It
omits FullReduction, unlike the umbrella module. Correct the earlier
dependency description and check the README as its own root.

Will the two remaining roots check once FullReduction fits again? See the
[measurements](../bench/history/2026_12_21_logrel_readme/README.md).
