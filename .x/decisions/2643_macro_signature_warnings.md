# Recognize macro blocks with function signatures

The pinned Agda implementation of
[mkMacro](https://github.com/agda/agda/blob/3d04bacca842729f9c0869b9287256321b5f450f/src/full/Agda/Syntax/Concrete/Definitions.hs#L1322-L1344)
marks a function signature as changed. Only that block's keyword
can be discharged for `UselessMacro`. Leave a block without a
signature undecided and keep checking the declarations themselves.

The warning suites passed. Under `-Werror` Agda 2.8.0 with
`--double-check` and the release checker accept a typed macro. Both
reject an unsigned macro and a missing signature after a typed macro.
Agda diagnoses the first as a bad macro definition while the checker
still reports an undecided warning there. The pinned `Data/Nat.agda`
check now reaches the list container instance at line 46.

The substitution control used 0.005 more mean user seconds and 32768
more bytes at peak. The fibration control used 147456 more bytes at
peak. Both comparisons precede the concurrent instance witness change.

See the [control measurements](../bench/history/2026_12_19_macro_signature_warnings/README.md).
