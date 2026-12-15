# Conversion dispatch modules

Compared `32b675cb8` with the completed conversion split in ABBA order
on arm64 macOS using the pinned OxCaml compiler and ordinary native
build flags. Test output matched for all 252 cases, including their
existing negative, fuel, and depth checks.

The allocation probe replayed 160 registered cases. Allocated bytes
matched in 155 cases and decreased in five. The total decrease per
probe execution was 5,530,416 bytes. The exhaustive interval comparison
accounted for 5,517,888 bytes, or 7.40% of that case, after replacing
nested list callbacks with a direct traversal of the same literals.
The projected-relation syntax view also allocates no heap storage.

The reference native suite retired 3.536–3.553 billion instructions.
The candidate retired 3.811–3.827 billion, an increase of 7.7% on the
means. User CPU time ranged from 0.29 to 0.31 seconds across both
variants. The instruction increase remains a follow-up for the native
test workloads.

The pinned command-line measurements produced byte-identical output and
diagnostics with matching exit codes. They cover Cubical's Prelude,
a level-order proof, a rejected nonvariant-argument example, and the
pattern and library HIR dumps. With one checker worker, the mean
instruction changes were +0.12%, −0.59%, −0.71%, −0.05%, and −0.54%
respectively. An initial additional reference run of the Abelian group
module reported a typing error in `Cubical.Foundations.Equiv.Properties`
at line 195. The table uses the successful Prelude and level-order
controls and the existing rejected input.

[Per-case samples](allocation.csv) · [Full suite samples](suite.csv) · [CLI samples](cli.csv) · [Decision](../../../decisions/1786_conversion_dispatch.md)
