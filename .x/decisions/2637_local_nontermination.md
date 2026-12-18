# Seal local helpers of a nonterminating definition

Mint.Example marks its entrypoint NON_TERMINATING and defines mutually
recursive helpers in its where blocks. Agda 2.8.0 checks this program.
Our group check rejected an ordinary helper alongside the sealed owner.

Extend [the rule for with-functions](2401_sealed_with.md) to functions
registered in a marked body. Scope the mark to body checking and restore
it on exit. Withhold each local function separately before its clauses
are installed. Include inferred and named where definitions. Keep let
bindings separate, preserve the rejection of mixed groups and keep
checking every helper's type, coverage and outstanding goals.

The native tests and Agda agree on a mutually recursive pair, the
termination error without the mark and the failure of a proof that
unfolds a named helper. The tests also reject a bad body, a hole and
an unrelated unmarked loop. No divergent code was executed.
See the [package runs](../bench/history/2026_12_19_local_nontermination/README.md).

One case remains conservative. Agda can reduce a local identity
function in a proof inside the same where block. Early sealing keeps
that proof stuck here. When could the checker safely expose such a
helper before the group closes?
