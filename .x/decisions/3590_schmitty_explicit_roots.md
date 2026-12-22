# Check both Schmitty parsers with explicit source roots

Count `Text.Parser.String` and `SMT.Theory.Class.Parsable` using the
manifest include paths. With library discovery, agdarsec's descriptor
adds `--guardedness` to Data.Singleton and Schmitty does not opt in.
Keep the import diagnostic for that configuration. Neither the source
files nor the manifest request the flag.

The explicit configuration passes under Agda 2.8.0 and all four ag2o
evaluators. Keep the other 26 files in the inventory and retain their
[upstream classifications](../bench/history/2026_12_22_agda_acceptance/files.tsv).
See the [checks](../bench/history/2026_12_22_schmitty_explicit_roots/README.md).
