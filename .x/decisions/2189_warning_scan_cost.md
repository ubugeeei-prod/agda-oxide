# 2189. Bound warning lookup by scan words and candidate comparisons

The spelling filter in imported usage warnings charged a step per byte
for every name. Importing Reflection exhausted a 100,000-step quotation
test and importing Float exhausted the 1,000,000-step logistic regression
example. Both reproduced locally at f7ec5ccd and in CI on both platforms.

Precharge the ceiling of the source length divided by eight per search.
The scanner advances a word at a time. Each first-byte hit also costs a
step for the scalar refinement and slice check, including unsuccessful
candidates. Names are bounded at 64 bytes and 32 entries. Early matches
still pay for the whole scan. No evidence, warning mode or checker limit
changes. A single multi-pattern pass could reduce work on large imports
if [measurements](../bench/history/2026_12_16_usage_scan/README.md)
show that repeated scans become material.
