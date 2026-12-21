# 3305. Reify solved levels in exported member signatures

Only retain named arguments through the local signature path while
local types can be deferred. Ordinary module aliases must reify solved
levels in their exported types. Keep the existing HIR fixture as the
regression check. Can a later optimization preserve solved levels
while retaining the names of other arguments? See the
[measurements](../bench/history/2026_12_21_exported_module_levels/README.md).
