# Compare function arguments before reduction on request

Agda 2.8.0's `--lossy-unification` permits a choice that ordinary
conversion would leave open. Two applications of a constant function
can have identical images for every argument. Under this option the
first comparison can commit to a particular argument, making a later
constraint fail. Treating the flag as a no-op changes both verdicts.

Follow `compareAs` in
[Conversion.hs](../fixtures/git/agda/src/full/Agda/TypeChecking/Conversion.hs).
Retain the function head and spine with the evaluated result at eligible
calls. Charge for the spine and avoid shortcuts that would lose the
original call. Ordinary observation forces the result. Keep the option
local to the checked module, including import and session boundaries.

Only solving comparison can try this rule. For equal eligible heads,
try spine comparison in a transaction. Check the reduced images without
solving before committing. On delay or mismatch restore assignments and
constraints and continue with ordinary conversion. Retain the ordinary
scope and occurs checks on assignments.

Projection-like functions can omit earlier arguments, so blindly
comparing them can solve an otherwise unsolved goal. Inspect the
principal domain, checked matches and use of parameters following
[ProjectionLike.hs](../fixtures/git/agda/src/full/Agda/TypeChecking/ProjectionLike.hs).
Track whether applying a module keeps the principal argument. Eight
copied-function controls caught accidental acceptance before this fix.

The option matrix agreed with Agda on 17 pairs with and without the
option. Another 34 projection and module controls agreed on 16 accepts
and 18 rejections. Four more chapter 39 cases agree, including early
commitment followed by failure. The independent per-function pragma
`INJECTIVE_FOR_INFERENCE` remains open. See the
[measurements](../bench/history/2026_12_13_lossy_unification/README.md).
