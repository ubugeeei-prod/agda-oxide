# Retain irrelevant goals when narrowing a metavariable

At `Data.Digit.Properties` line 35 the two underscores in
`inject≤-injective _ _ n m` are irrelevant proof arguments. The
composition checks its first function under an extra hidden binder.
When the middle family becomes independent of that input, narrowing
replaces each proof goal by a fresh metavariable over fewer arguments.
Only the original head carried the mark that allows conversion to
reuse a checked witness. The new head stayed open even after meeting
the evidence in the type of `showDigit`.

Copy the irrelevant goal mark alongside the birth and source origin
when making the restricted head. Leave ordinary goals unmarked. The
existing evidence comparison must still find a witness, and assignment
must express it using the retained parameters. The original typed
obligation stays in place. No reduction or termination rule changes.

The native test drops one variable, checks that its witness cannot
solve the restricted goal, then supplies the retained variable.
An ordinary metavariable in the same narrowed scope remains open.
The `NarrowedEvidence` example in `unify.agda` checks the composed
injection and its reduction under Agda 2.8.0 `--safe --double-check`
and agx. Both reject an extra irrelevant argument with no corresponding
witness, an unspecified witness in the expected equality, and reversed
endpoints in the injection.

On standard library revision `2a5a0dec0` both `Data.Digit.Properties`
and `Data.Nat.Show.Properties` previously stopped at the first
underscore. Each now checks four definitions.

[Paired dependent composition checks](../bench/history/2026_12_13_narrowed_evidence/README.md)
