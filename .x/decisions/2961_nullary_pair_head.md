# Retain the free tail after matching a nullary constructor

In Graded Type Theory's logical relation transitivity proof, matching
an identity view left a slot of the form `(rflₙ , p.snd)`. The type
and level arguments of `⊥-elim` at line 487 received the reconstructed
pair, which prevents pattern inversion.

For new typed arguments, use the remaining second projection if the
head is a nullary constructor. Check the owner and projection of a
defined eta pair with two relevant fields. Exclude capture and active
rewriting. Leave existing and generalized metavariables unchanged.

Agda 2.8.0 under `--safe --without-K` with `--double-check` accepts
the reduced empty elimination and reflexivity at the surviving index.
The previous release left both implicit arguments unresolved. Both
checkers now accept those examples and reject reflexivity between
the free index and zero.

See the [control measurements](../bench/history/2026_12_21_nullary_pair_head/README.md).
