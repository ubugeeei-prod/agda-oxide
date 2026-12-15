# Distinguish a re-export from a use of a warned name

A parameterless module containing only argument-free imports after its
header, with only option pragmas before it, has no terms using imported
names. Check this once per source. Continue applying import warnings and
preserve usage warnings in exported interfaces. Keep refusing undecided
fatal usage warnings when a source can contain a use.

Agda 2.8.0 and all four modes accepted both direct and renamed exports
of a constructor marked with WARNING_ON_USAGE and rejected uses of
both names. The Ag2O refusal for actual uses remains conservative and
differs in wording and location. Tests cover transitive exports and a
separate fatal WARNING_ON_IMPORT.

[Combined verification](../bench/history/2026_12_16_public_selections/README.md)
includes five further Cubical Mini modules importing Float or Reflection.
Can all resolved occurrences be tracked precisely enough to report the
warning at the use even with a fatal warning policy?
