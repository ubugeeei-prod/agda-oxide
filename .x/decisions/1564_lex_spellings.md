# Keep the current token spelling reader

Keep [`Lex.text`](../../agda-oxide/syntax/lex/lex.ml) unchanged. A profile
of a real `ag2o check` process over the standard library found more
top-of-stack samples here than in any other lexer function. Most samples
were outside the lexer. We tried reducing the work of returning a token's
spelling to see whether this saved time across imported modules.

The [measurements and raw pairs](../bench/history/2026_12_15_lex_spellings/README.md)
compare two implementations with the existing reader. Both use the token
index check and the two boundaries from [decision 1548](1548_lex_boundaries.md),
return the empty string at EOF and leave longer spellings to `String.sub`.
The common one-byte case is where they differ.

- A table of 256 immutable strings covered every byte, including malformed
  UTF-8. The table retained 6,152 bytes on the test host and no source
  references. It reduced allocation in a full spelling pass by 60.58–65.76%
  and CPU time by 24.53–30.19%. But ten of twelve 46-root process pairs
  used more peak memory. The first eight pairs showed a median increase
  of 3.29%. The fixed table size alone cannot explain that increase.
- A direct copy used the source itself for a one-byte input. For a
  one-byte token in a longer input it loaded the byte at the token start,
  wrote it into a fresh one-byte buffer and published the string. The
  concrete range guarantees a byte at the start. Spelling CPU fell by
  2.64–9.30%. In eight 46-root process pairs, retired instructions fell
  by 0.21% but wall time changed by +0.02% and CPU time by +0.03%.
  Three of four smaller successful checks also took longer in both runs.

Both readers preserved tokens, diagnostics and parser output across
2,819 files. Native release tests covered invalid indices, all 256
final bytes, EOF and allocation bounds. CLI comparisons required equal
stdout, stderr and exit status, including a malformed input and a
source-byte limit refusal.

Neither approach gave a consistent time improvement for a complete
check without a peak memory tradeoff. The cause of the peak memory
change remains open. Future work could measure how long callers retain
spellings and whether they need an owned string at all.
