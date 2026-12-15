# Preserve progress while filling toolchain caches

New cache inputs intentionally require one cold compiler build per platform.
Repeated main pushes must not cancel that build before it can save the cache.
Retain the running main verification and let GitHub keep the latest pending
revision in the same concurrency group. Pull-request runs still cancel an older
run of the same ref.

This lets implementation continue without waiting for each CI run or repeatedly
discarding toolchain setup. Acceptance still requires success on the final
revision; a successful earlier run is not evidence for a later commit. Keep
verification and oracle artifacts tied to their exact commit SHA.

The [remote validation runbook](../remote_development.md#keeping-main-verified)
uses the full SHA to select a run. On 2026-12-15, the lookup for `2d1cae535`
returned [run 49452414848](https://github.com/ubugeeei-prod/agda-oxide/actions/runs/49452414848).
Both native architectures, the upstream oracle, and the fixture manifest job
passed for that SHA.
