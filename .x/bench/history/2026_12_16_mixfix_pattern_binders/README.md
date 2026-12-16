# Mixfix clause heads and unmatched parts

## Pinned module

Checked the original `standard_library_meta/Tactic/Rewrite.agda` with
SHA-256 `e6c80c1e96a590c09231e061c5caedfc720fc4cf881d1e6a592bbeeadf804cdf`.
The include roots in order were `standard_library_meta` at
`e0a5dd0fb46df9d056b1fe1296afec14e222a8ff`, `standard_library/src` at
`2a5a0dec0a3cb5c87468ce101388a513d39dbf10` and
`standard_library_classes` at `a21d7b5ed8326cbe2f10ac13bd3c6cbee12d2caf`.
Each fresh `ag2o check --jobs 1 --diagnostics compact` process received
these three `--include` arguments and a single `--eval-mode`. All used
the default checker limits.

Baseline `f7ec5ccd` failed at 162:6 during operator parsing.
[The clause retry](../../../decisions/2195_mixfix_pattern_binders.md)
checked all 105 definitions.

| Mode | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 5.12 | 5.01 | 331857920 |
| cached | 5.13 | 5.01 | 331268096 |
| native | 5.11 | 5.01 | 331350016 |
| projection | 5.29 | 5.16 | 332922880 |

Agda 2.8.0 accepted this module and `Tactic/Rewrite/Tests.agda` on
copies with `--no-default-libraries` and a library file listing the
standard library and classes. Ag2O still rejects the tests at 19:5
when passing an equality proof to a macro expecting a reflected term.

## Equal output

In a separate copy, rename both occurrences of `is` to `indices` on
each of lines 162 and 165. The control's SHA-256 is
`82fefd2c87928833f910a3b62e2ce82aa7342afe74d68f8a6d016a9f761b707d`.
This avoids triggering the retry and measures the common successful
path. Both binaries produced identical compact output for 105 definitions.
Only the unmodified source counts towards coverage.

[Four ABBA samples](samples.tsv) used reference mode, a shared Apple M2
Max and OxCaml 5.4.0+ox. Darwin `/usr/bin/time -lp` measured the complete
process. Median wall time was 5.330 s before and 5.225 s after. Median
user time was 5.195 s and 5.125 s. Peak RSS stayed between 332,496,896
and 332,922,880 bytes. Wall ranges overlap, so these samples establish
no speedup.

## Controls

All four modes and Agda 2.8.0 with `--no-libraries --double-check`
accepted three reduced cases with the binder alone, a section in the
macro body and a complete constructor pattern. All rejected a mistyped
body, repeated binder, field delimiter, complete nonconstructor
operator in argument position, constructor applied to the wrong type
and competing `_eq_`. Diagnostics differ for some failures. Ag2O
reports a repeated binder directly and identifies the nonconstructor
where Agda checks the binder equality and rejects the clause grammar,
respectively. For `_eq_`, Ag2O rejects the head and Agda reports
ambiguity in the body.

The patterns, operators, clauses, copatterns and elaboration native
suites passed 324 cases in total. The lint alias passed. Both Agda
with double checking and Ag2O checked the neighboring `patterns.agda`
specification.
