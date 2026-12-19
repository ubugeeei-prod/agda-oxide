# Cubical Mini after displayed morphisms

The release build of d26ec3379 checked all 449 Cubical Mini paths
in the [cumulative inventory](../2026_12_19_cubical_mini_displayed_morphisms/current.txt).
The [per-path counts](replay.tsv) agree in reference, cached, native
and projection modes. Every row from the [400-path replay](../2026_12_19_cubical_mini_square_dependents/replay.tsv)
is unchanged.

Each of the 1,796 checks used a fresh process, one job, compact
diagnostics, the package src root and default limits on the
[prepared source export](../2026_12_19_cubical_mini_binary_tree/README.md).
Each mode returned one success per path in inventory order and no
standard error output. This replay adds no paths to package coverage.
