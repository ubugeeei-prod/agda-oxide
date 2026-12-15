# 1598. Match evaluator models to the implementation units

The planned evaluator decomposition separates primitive reductions, the
scope bound of a live transport and casts over an identity family. Give
these obligations matching homes in `eval_primitives`, `eval_limits` and
`eval_identity` now. Keep the shared natural order and arithmetic facts
in `eval_bounds` and keep all names exported by `eval`.

Both Agda 2.8.0 with double checking and Ag2O accepted the same consumer
of the original 115 names. Each of the four Ag2O modes checked 1,196
definitions over the 19 files. Scoped formatting, lint and installation
of the additional proof modules passed. The models of scope and direct
projection describe the relevant invariants. They leave caching, actual
term recognition and the remaining reduction cases to executable checks.
