# Refresh captured pairs after splitting a constructor field

An index equation can refine a captured pair to `(tag x , p.snd)`.
When the next pattern splits `x` into `src n`, the pair precedes the
flexible part of the telescope. Its first field used to keep the old
variable. A later implicit type argument then depended on a variable
that was no longer available.

Remember the earliest partial refinement in the context. Refresh
values and types from that point on later splits, preserving the
existing bounds on which variables can be solved. Dropping a prefix's
entire refined suffix also resets this lower bound.

Agda 2.8.0 with `--double-check --safe --without-K` and the new
checker accept the reduced dependent pattern and reject the constructor
of the wrong record. The release control with this change checks
2,151 definitions of Graded Type Theory's logical relation Hidden
module in reference mode. Previously the binder at 960 was rejected.
The other evaluation modes still need an independent replay.

See the [control measurements](../bench/history/2026_12_21_captured_pair_refresh/README.md).
