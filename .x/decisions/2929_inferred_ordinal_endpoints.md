# 2929. Recheck the ordinal infimum and cumulative hierarchy

After 6a522ced6, rerun the importers individually. The infimum
and hierarchy roots agree in all modes. The hierarchy addendum and
BuraliForti still exceed a checking resource limit. In the latter
case the diagnostic points to Groups.Free. Keep both roots pending
even though ordinary Agda accepts them.

Can checking retained values avoid repeatedly traversing closed
solutions without losing occurrence or scope checks? See the
[measurements](../bench/history/2026_12_21_inferred_ordinal_endpoints/README.md).
