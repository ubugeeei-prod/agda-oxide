# Captured indices in pattern lambdas

[Decision 1426](../../../decisions/1426_captured_indices.md)

At ef685521 a split in Decidable.Internal.Substitution stops at
1171:19. After the change a single reference process checks all
1,110 definitions. Agda 2.8.0 accepted the unchanged module using
the [pinned libraries](../2026_12_15_substitution_conversion/README.md#original-sources).

The [clause tests](../../../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
and related probes use a datatype indexed by a term whose kind has
two constructors. Agda with `--double-check --no-libraries` and all
four Ag2O modes agreed on seven examples. A lambda, a lambda in a
parameterized module, a where function and a correct equation passed.
Missing a branch, returning a term instead of its kind and stating the
other answer failed.

## Cost

Use the [reference command](../2026_12_15_qualified_sections/README.md#replay)
on `Definition/Typed/Stability.agda` with pinned OxCaml on Apple
silicon. All four fresh processes printed the same 373-definition
result. The prototype checked the source slot by looking up its
active pattern. The committed code passes that slot directly.

| Version | User seconds | Instructions (billions) | Maximum RSS (bytes) |
| --- | --- | --- | --- |
| ef685521 | 8.39, 8.86 | 78.127, 78.107 | 944717824, 946765824 |
| Prototype | 8.22, 8.28 | 78.078, 78.062 | 946077696, 947175424 |

These `/usr/bin/time -lp` samples ran before, after, after, before
under load. Mean instructions fell 0.06% and peak memory rose 0.04%.
