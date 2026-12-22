# 3533. Bound the remaining HoTT-Intro roots by the W-types chapter

The [sequences record](3521_hott_intro_sequences.md) left W-types and
the book entry point pending. Every evaluator rejects W-types at a
composed recursive call that pinned Agda 2.8.0 also rejects without
auto-inlining. Keep the termination rule. Do not treat W-types or
its 66 importers as semantic gaps. Treat `OEIS-A000001` as the
only remaining HoTT-Intro root, and check it only with observable
memory and an upstream verdict. See the
[measurements](../bench/history/2026_12_22_hott_intro_w_types/README.md).

A fresh pinned Agda run reproduced both the termination failure and the
dependent equality failure. Record one import edge per dependent module
so the bound can be checked against the sources. Keep all 67 inputs in
the denominator. The independent OEIS check was stopped at a sampled
RSS of 7,068,944 KiB without a verdict.

Under [3579](3579_agda_accepted_coverage.md), keep the same inventory
and exclude these 67 files from the second rate. A separate explicit
include run reproduced both failures without the library descriptor.
The manifest has no additional flags. Keep the independent OEIS file
in both denominators pending a verdict.
