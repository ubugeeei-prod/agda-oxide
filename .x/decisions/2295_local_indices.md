# 2295. Resolve pending instances before retrying a local split

At [Group.Base](https://github.com/agda/cubical/blob/f92da774dd687f717fd0db4e095768e1b73c7a8f/Cubical/Homotopy/Group/Base.agda#L207)
the type of a local argument projects the carrier of a pointed space
indexed by an overloaded zero. The enclosing use supplies information
for the local signature. Leaving the literal instance and its equations
pending until after the last split made the checker reject the first
Boolean pattern at an unknown type.

After checking that use, run the existing deferred solver when a
Cubical definition is waiting and both instance obligations and
postponed equations remain. Keep unresolved obligations for the normal
final checks. Do not infer the datatype from the patterns.

The regression imports the converter and the dependent map from another
module. The old checker rejected its first clause. Agda 2.8.0 and all
four evaluators accept the complete definition and reject a missing
branch, a wrong endpoint, a different index and a competing converter.
The seven definitions from the [earlier reduction](2289_composition_carrier.md)
now pass with the original literals. The full module still fails at
the split on line 244, so the coverage ledger does not change.

[Measurements](../bench/history/2026_12_16_local_indices/README.md)
include the slower explicit-zero control.
