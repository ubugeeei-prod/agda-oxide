# Avoid copying candidate substrings during fixture checks

The fixture audit searches each tracked source for a file-level notice. The
previous predicate copied a full candidate substring at every possible offset.
Find the next occurrence of the fragment's first byte, then compare the
remaining bytes in the original text. This preserves empty-fragment behavior,
overlapping candidates and bytewise matching.

Both verifiers checked all 52 pinned fixtures. A temporary pinned fixture
with a tracked, unreviewed SPDX line produced the same failure and exit code
in both binaries. Exhaustive comparison for texts up to seven bytes and
fragments up to five bytes using `a`, `b` and NUL covered 1,193,920 pairs.
See the [fixture audit benchmark](../bench/history/2026_12_15_fixture_audit/README.md)
for the measured effect.
