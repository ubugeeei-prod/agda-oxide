# Compare stuck type families at their argument domains

In WellScoped, two variables of a singleton record index the same
membership family. The family cannot reduce on an unknown list.
Untyped comparison cannot recover the singleton domain.

Extend the typed retry for type equality to applications of one
function rigidly stuck on both sides. Check the telescope in order
and require a sort at the end. Use the existing argument comparison
for singleton eta. Leave flexible blockers on their usual retry path.

Agda 2.8.0 with double checking and the updated checker accept the
membership example and reject the no-eta variant. The regression also
rejects a changed natural index. The pinned project scan accepted 26
of 101 modules, up from 21, without any incomplete checks.

See the [control measurements](../bench/history/2026_12_18_stuck_family_domains/README.md).
