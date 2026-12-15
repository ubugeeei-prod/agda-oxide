# Spine inspection modules

Compared `ea38839f9` with the spine inspection extraction on arm64 macOS
using the pinned OxCaml compiler. The same native flags built both
variants, including the normal test flags for their callers.

The entire native suite produced identical named output for all 252
cases. A test executable reused the registered spine, lambda read,
evidence, variance, and conversion cases and recorded allocated bytes
for each case after a full collection. All 65 cases matched in ABBA
order. The standard native suite retired 3.533–3.534 billion instructions
before the move and 3.531–3.537 billion afterward.

An initial version also passed recursive spine dispatch through a
conversion callback. It preserved output and allocation but retired
2.88% more instructions across the native suite. The committed version
keeps the recursive comparison calls together.

[Per-case samples](allocation.csv) · [Full suite samples](suite.csv) · [Decision](../../../decisions/1706_unification_spines.md)
