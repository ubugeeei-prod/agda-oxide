# 2937. Keep opaque instance bodies under their checked binders

A checked instance may have a function parameter whose body cannot
be reflected. The waiting tactic only needs the binder. Traverse the
global witness telescope with the checked operands. Reflect ordinary
arguments directly. For an opaque lambda retain the checked body and
its instantiated type with the original scope. Refuse missing operands,
open metas in the body, nested stand-ins and unsupported binders.
Unquoting requires the existing equivalent-context check, including
prefix identity, binder visibility and conversion of the domains.

Agda 2.8.0 double checks the reduced path example and rejects both
moving the body outside the binder and replacing its interval domain
with Nat. The release build agrees. Lint and 1,450 focused cases passed.

Can the same visibility boundary support reflected copattern tactics
without exposing unavailable syntax? See the
[measurements](../bench/history/2026_12_21_instance_bodies/README.md).
