# Accept TERMINATING outside safe mode

[Decision 0938](0938_non_terminating_functions.md) kept `TERMINATING`
unsupported because it admits a definition whose termination is not
checked. The owner chose to accept it as Agda 2.8.0 does outside
`--safe`. agda-prelude uses it in `Tactic/Reflection/Quote.agda`, which
43 of its unchecked files import, and in five other modules.

A `TERMINATING` pragma before a signature marks the declared names, and
one between a signature and its first clause marks that function. One
before an old-style `mutual` block or an `unquoteDecl` covers every group
that closes while that declaration is checked. When a group closes, it
skips the termination check if any member is marked, as Agda folds the
pragma into the termination setting of the mutual block. The definitions are otherwise checked as usual, including
coverage and goals, and they reduce normally. Evaluation of a looping
marked definition is bounded by the step budget like any other work.
Under `--safe` the existing `[SafeFlagTerminating]` diagnostic still
rejects the pragma. Other placements remain unsupported.

Agda 2.8.0 and Ag2O agree on four controls: a non-structural `half`
accepted with `half 6 ≡ 3` by reflexivity, the same file rejected under
`--safe`, rejected without the pragma, and rejected for `half 6 ≡ 2`. The
[pragma cases](../../agda-oxide/semantics/elab/declarations/pragmas_checking_options_test.ml)
add a looping definition and a forward-declared mutual pair. The feature
cases `ex11_terminating_pragma`, `ex12_terminating_blocks` and
`ex16_terminating_unfolds` of chapter 26 now agree with Agda, and
`ex13_terminating_under_safe` stays rejected. Agda-prelude's `Quote`,
`Deriving/Eq`, `Reright` and `Printf/Prelude` now check.
