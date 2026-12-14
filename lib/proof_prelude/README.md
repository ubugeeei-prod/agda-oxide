# Proof prelude

`proof_prelude.agda` holds the equality, order, arithmetic, Boolean, and list
lemmas that many colocated specifications need. It depends on no
implementation, and no implementation depends on it. It uses only Agda's
builtin modules under `--safe --without-K`.

A specification imports the names it uses with an explicit `using` list:

```agda
open import proof_prelude using (sym; trans; cong; _≤_; z≤n; s≤s)
```

`.x/verify/verify.ml` adds this directory to the include path of every
specification check. That covers pinned Agda (`-i lib/proof_prelude`) and
every ag2o mode of `@@self` (`--include lib/proof_prelude`). The prelude is
checked on its own by both checkers, and its sources are part of every proof
stamp, so editing it checks every specification again. The include is a plain
relative directory, so no symbolic link is involved.

Keep the prelude small and general. A lemma belongs here only when several
specifications use it in the same form. A specification may keep a local
lemma that differs in strength or in its implicit arguments.

The package `agx-proof-prelude` installs `proof_prelude.agda` in its library
directory, next to the specifications the other packages install. To check
an installed specification that imports it, add both directories:

```sh
agda --no-libraries --safe --without-K \
  -i "$PREFIX/lib/agx-sexp" -i "$PREFIX/lib/agx-proof-prelude" \
  "$PREFIX/lib/agx-sexp/sexp.agda"
```
