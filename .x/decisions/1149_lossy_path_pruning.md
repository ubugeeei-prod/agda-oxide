# Keep named carriers through a lossy path comparison

The section proof in `Cubical.Homotopy.HiltonMilnor` composes an
overloaded injection with a projection. To choose the injection, Agda
2.8.0 first infers the pointed types of the enclosing map. The trace
from `-v tc.meta.assign:25` shows both pointed types being assigned
before the family at the projected argument is pruned. The underlying
carrier alone would leave the distinguished point unknown.

In `--lossy-unification` mode, use the ordinary renamer for a
full-context solution. It preserves named calls nested inside a
datatype application. The quotation shortcut reduces a carrier
function to its projection and loses the argument that determines the
point. Other inference modes keep the shortcut.

Comparing two such calls may prune an unused path application from
a metavariable's spine. That solves the original head but leaves an
equation on the smaller one. Within the existing trial, retry a
single newly postponed direct argument once. Require progress, a
solved flexible head, the same level and inversion depth, and no
guard. Leave earlier equations untouched. The trial still rechecks
the images without solving and rolls back on disagreement or any
remaining delay.

The [regression](../../agda-oxide/semantics/elab/declarations/pragmas_test.ml)
uses two constructors named `inr`. Switching the input projection,
replacing the named carriers by raw projections, or disabling lossy
unification makes the example fail. Agda 2.8.0 with double checking
and all four Ag2O evaluators agree. The
[equal-output control](../bench/history/2026_12_14_lossy_path_pruning/README.md)
records the extra work of preserving the calls.
