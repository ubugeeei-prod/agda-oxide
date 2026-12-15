# Try a live index before committing an erased split

`Scope.In.inSingCase` matches a run-time index and an erased proof whose
type depends on that index. Trying the proof first sees two possible
constructors. Splitting the live index determines the proof constructor
and leaves the nested absurd pattern to check.

Report the several-constructors result through the existing undecided
split path before compiling any branch. The case compiler can try a
later refinement and retry the proof in the resulting context. If the
proof still has several constructors at the end of the search, the same
erasure diagnostic is reported. The existing single-constructor checks
still apply to the chosen split.

Pinned Agda 2.8.0 with `--double-check` and all four Ag2O modes accept
the reduced membership example. Both reject an unrelated erased Bool
split. The original Scope prefix through `inSingCase` checks 31
definitions in all four modes. The six remaining Scope paths reach the
local signature diagnostic at `Scope/In.agda:192:10`.

The 33 pattern cases, 47 clause cases, two differential cases, formatting,
lint, and the 666-line audit passed.
