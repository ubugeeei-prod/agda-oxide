# 1211. Declare a recursive local helper after its imports

[1209](1209_recursive_where.md) introduced an inferred signature before
checking a single recursive pattern lambda. In the pinned
[Class.MonadTC](https://github.com/agda/agda-stdlib-meta/blob/e0a5dd0fb46df9d056b1fe1296afec14e222a8ff/Class/MonadTC.agda#L419-L430),
`findMeta` follows an open import that supplies `_<∣>_`.

Move the signature check to the declaration loop. Process imports and
opens in order, then consider a single remaining clause only in the
local where context with no pending signatures or previously declared
names. This lets the saved scope include earlier imports and catches a
clash with an imported name. It keeps later opens out of scope and
leaves nonrecursive lets on their existing path.

Agda 2.8.0 with `--safe --double-check` and all four Ag2O evaluators
check the computation law in `declarations.agda` and controls for
combined and separate imports and opens. They reject forward and
escaping references, a conflicting name, an earlier invalid open and
nondecreasing recursion. Native declaration, import and termination
tests check the implementation. Ag2O now checks `Class.MonadTC` with
188 definitions at the default budget.

The [paired timings](../bench/history/2026_12_14_local_imports/README.md)
cover local imports in previously accepted helpers.
