# Verbosity oracle

Use Agda 2.8.0 built with the debug flag, pinned at
`3d04bacca842729f9c0869b9287256321b5f450f`. Each row of
`verbosity.tsv` gives the exact pragma words, Agda exit status and
ordered output markers or error text. The first row has no flags.

For each row, prepend `{-# OPTIONS F #-}` and a newline to `probe.txt`,
replacing `F` with the first column verbatim. Save it as `probe.agda`
in a directory outside any Agda library. Check each version independently
with `agda --no-libraries --double-check --ignore-interfaces probe.agda`.
For an integrated comparison run `ag2o check --no-libraries --diagnostics
compact probe.agda` on the same source.

For success, take the lines starting with `PROBE-` in order and join
them with one space. Exclude checker progress and internal trace output.
For rejection, compare the option diagnostic after removing its location
and category. Agda returned 0 in 30 cases and 42 in the other 20.
Compare accepted and rejected outcomes across checkers, allowing for their
different exit conventions.

The isolated OxCaml option projection compared the 15 namespace and
level pairs used by the sample against each accepted configuration.
All marker sequences and all rejected option messages matched Agda.
An integrated run additionally checks execution and rendering.

The integrated checker matched all 30 ordered traces and 20 rejections.
The comparison caught three separate mutations that used a strict
threshold, took the first matching prefix, or accepted digit separators.

The measurements below compare 56c7b82e (ag2o798) and that revision
with the verbosity implementation (ag2o799).

## Filtered reflection messages

Use macOS arm64 on an Apple M2 Max with OxCaml 5.4.0+ox.
Create `filtered.agda` from the following source. Repeat just the
last two lines for suffixes 0 through 199, with a final LF.
Agda 2.8.0 accepted it with `--safe --no-libraries --double-check`.

```agda
module filtered where
open import Agda.Builtin.Reflection using (bindTC; debugPrint; strErr; unify; lit; nat)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Nat using (Nat)
trigger0 : Nat
trigger0 = unquote λ h → bindTC (debugPrint "allTactics" 100 (strErr "filtered" ∷ [])) λ _ → unify h (lit (nat 1))
```

Run `/usr/bin/time -lp -o timings ag2o check --jobs 1 --safe --no-libraries --diagnostics compact`
with 48 copies of the same path in the argument list for timer resolution.
Warm each binary once with that batch. Start a fresh process per sample,
alternating the first build across [five pairs](pairs.csv) on a shared host.
All ten runs exited successfully with byte-identical stdout, 48 reports
of 200 definitions and empty stderr. In a separate single-file control,
prepending `{-# OPTIONS -v allTactics:100 #-}` made ag2o799 emit exactly
200 lines of `filtered` on stderr.

| Per-process median | ag2o798 | ag2o799 |
| --- | ---: | ---: |
| CPU seconds | 0.41 | 0.41 |
| Peak RSS bytes | 27,590,656 | 28,655,616 |
| Retired instructions | 4,626,902,412 | 4,628,828,664 |

CPU is the sum of user and system times per sample, each reported to
hundredths of a second. The medians agree at that precision. Median peak
RSS increased 3.86% and instructions increased 0.042%.

| Input or build | SHA-256 |
| --- | --- |
| filtered.agda | `3c40f088774f390c0824d1d65118303e3ee95f580ff4b866ba99321876fdffde` |
| ag2o798 | `2cd08dc6832f43a3fb6bb7874c739ddaee876dc01605f5e0a692a08069bd8396` |
| ag2o799 | `18ecaaddb5a3fb57edd9b78d15ca72fa638c9716c6fb1d6617374dd30b0b8f09` |
