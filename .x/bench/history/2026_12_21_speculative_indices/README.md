# Track shared constructor indices in speculative unification

On the DecEqFast fixture the checker reaches the section declaration
at line 375 from the speculative comparison at line 273. No path is
added at this point. The reduced tests exercise rollback both directly
and in a local context. Agda 2.8.0 and the release checker accept those
cases and reject a committed hole and a false equality. Native tests
also reject an extra open obligation and unrelated unknowns.

[Alternating controls](control_8.tsv) checked Tactic.ReduceDec
(35 definitions) under the reference evaluator with one job and
compact diagnostics. A includes the earlier delayed clauses, field
and name word changes at 78c980aef. B includes those and speculative
index tracking at e8c7e5cfa. User time rose from 5.110 to 5.300 s
on average, maximum RSS fell from 353,206,272 to 350,994,432 bytes.
The two builds include unrelated upstream changes.
