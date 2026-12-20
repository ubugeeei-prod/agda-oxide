# 2857. Check the Klein bottle public module

The top-level Klein bottle module re-exports Base and Properties.
Check it separately after [the winding computations](2856_klein_winding.md)
because the coverage unit is a source file. It has no local
definitions and both public imports must succeed. Do not infer
success for clients such as EPA2020, whose torus example still
requires composition in an inductive product. See the
[measurements](../bench/history/2026_12_20_cubical_klein_exports/README.md).
