# 3079. Open closed telescope prefixes without rebuilding intermediate domains

Instantiating each intermediate domain of a local signature rebuilds
large checked indices. Open up to 64 consecutive syntactic Pi binders
of a closed telescope in their original argument environment. Retain
the ordinary path for rewriting, line and endpoint checking, capture
and non-unique inference. In termination checking recover indexed
domains before branch refinement and keep the sized traversal. During
refinement reuse earlier types only while their environment is still
an identity prefix.

Can other nested splits avoid normalizing unused indices while retaining
the same rejection behavior? See the
[measurements](../bench/history/2026_12_21_closed_telescope_domains/README.md).
