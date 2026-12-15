# Collect generalizable variables under erased arrows

The pinned Scope module `Utils.List` declares `All` with the parameter
`(b : @0 a → Set ℓ′)`. During telescope binding, the checker collects the
variables to bind as hidden parameters. Its source walk visited ordinary
arrows and missed `ℓ′` inside the erased arrow. Elaboration then stopped
at `Utils/List.agda:18:38` with the type-signature generalization diagnostic.

Visit the domain and codomain of an erased arrow in the same order as an
ordinary arrow. The existing scope and identity checks select the
variables, and the existing quantity rules check the resulting types.
The regression test also puts generalizable levels on both sides of one
erased arrow.

Pinned Agda 2.8.0 accepted the reduced case and the original Scope
source with its library settings. All four Ag2O evaluation modes checked
the reduced case and reported seven definitions for the original source
in a diagnostic checkout that omits `--erase-record-parameters`. An
erased variable used at runtime was rejected by Agda and in all four
Ag2O modes. The datatype and generalization suites, formatting, lint,
and 666-line audit passed.
