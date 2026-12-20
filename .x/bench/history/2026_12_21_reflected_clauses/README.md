# Delay reflected clauses with unresolved index types

The pinned standard-library-meta Tactic.Derive.DecEqFast now reaches
line 195 from line 189. It still fails an occurs check. No new path
is counted here.

The reduced declaration passes Agda 2.8.0 with `--double-check`
and the release checker. Both reject missing coverage and an incorrect
equality. The native head operand and elaboration suites passed.

[Alternating runs](control_3.tsv) use the release build at 78c980aef
before and after the change. Tactic.ReduceDec checked 35 definitions
in reference mode each time with compact diagnostics, one job and
the three pinned include roots. Mean user time rose from 5.775 to
5.830 s and maximum RSS from 353,615,872 to 354,058,240 bytes.
