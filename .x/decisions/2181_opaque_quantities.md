# Recognize quantities in opaque signatures and a single induction directive

The first unresolved token in Cubical Mini's HLevel.Base was a quantity
in a signature inside an opaque block. Opacity restricts unfolding and
does not change how a typed binder's quantity is checked. Visit direct
signatures with the existing signature walker. Keep the checks on the
declaration body and on the scope of erased variables.

Data.Container.Base specifies induction, eta and a constructor. Track
the first `inductive` independently of the other two directive classes.
A second directive remains visible, as does every `coinductive` token
since that token can also raise CoinductiveEtaRecord.

Three positive controls pass both Agda 2.8.0 with `--double-check` and
Ag2O under `--erasure --without-K -Werror`. They cover a hidden erased
carrier, an erased domain under opacity, and an inductive record with eta.
Both checkers reject repeated induction, conflicting induction, relevant
use of an erased variable and a quantity on a clause. The latter rejection
occurs during parsing in Ag2O. [Measurements](../bench/history/2026_12_16_mini_foundations/README.md)
include the original record. HLevel.Base still stops on a nested absurd
lambda and is excluded.
