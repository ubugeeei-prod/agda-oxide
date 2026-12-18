# Compare distinct applied level heads before readback

Release A (5b72c0221) and B (the [change](../../../decisions/2553_applied_level_heads.md))
checked the pinned Abstract Binding Trees module `src/Substitution.agda`
with both manifest roots, reference mode, compact diagnostics and one job.
All eight fresh processes produced identical output. The
[alternating runs](controls.tsv) averaged 1.0000 and 0.9725 seconds
of user CPU. Maximum resident sizes were 198541312 and 199294976
bytes respectively. Other checks ran concurrently.

For a completed HoTT-Intro workload, the same builds, modes and
invocation order checked `book/17-univalence.agda` using the package
root. The [eight runs](univalence.tsv) agreed on 246 definitions.
Mean user CPU was 3.01 and 2.81 seconds respectively, with peak
resident sizes of 303,644,672 and 286,621,696 bytes. Concurrent checks
affect the timings. This comparison makes no speed guarantee for
chapter 18, which did not complete within its default limit.
