# 2157. Check local and anonymous module selections

An anonymous module can re-export names through its surrounding scope.
A where block has module scope too. Visit each block when determining
which public selections and value renamings the import checker can
decide. Keep bare imports, private opens and explicit module renamings
subject to their own checks.

Under fatal warnings, Agda 2.8.0 with double checking and all four modes
accepted public opens in anonymous modules, repeated public markers and
local field renamings with and without public. Missing exports and a
local renaming onto a retained field still fail. The native tests cover
both outcomes. Cubical Mini's Prim.Glue now passes its original options.

The [seven fixture checks](../bench/history/2026_12_16_cubical_mini_families/README.md)
also use [record renaming](2152_record_open_renaming.md),
[carrier levels](2154_constrained_carrier_levels.md),
[explicit sorts](2155_dependent_family_sorts.md) and
[constructor indices](2156_common_instance_index.md). The combined
Foundations.Notation root still hits an inline record constructor in
Agda.Builtin.Cubical.Equiv.
