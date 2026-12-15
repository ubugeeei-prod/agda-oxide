# Separate operator notation, joined parts, matrices and JSON scalars

Keep each handwritten source within 666 physical lines by separating
responsibilities. The mixfix resolver keeps precedence, backtracking and
ordinary applications together. Private modules define notation and
expand joined parts. They share one token and tree representation,
including the original atom identities. The public interface is unchanged.

Move the matching hole and token-position proofs and tests alongside
those modules. Give size-change matrices their own suite. The test names
match the original 33 mixfix and 25 size-change cases exactly, including
the generated comparisons and allocation check.

Move surrogate arithmetic, string escapes and integer conversion into
`json_scalar.agda`. Keep arrays and member lookup in `json.agda`.
Re-export the moved declarations with explicit imports. Install all
proof sources and check them under the [sibling rules](1613_proof_siblings.md).
The two JSON files retain 209 definitions across all four evaluators.
Upstream Agda checked all six affected or adjacent specifications with
`--safe --without-K --double-check`.

## Resolver cost

Compare the `206ffd917` resolver with the release library on Apple M5 Pro,
macOS arm64, pinned OxCaml 5.4.0-ox9 with `-g -O3 -zero-alloc-check all`.
Compare displayed trees, error positions and exhaustion for step limits
0 through 128 and the default. Time resolution on reused token arrays,
also timing joined parts with token construction. Alternate order, discard
two warm-ups and take median paired CPU changes over 11 pairs. Allocated
bytes agreed in every pair.

| Workload | Calls per batch | CPU change |
| --- | ---: | ---: |
| Split `if_then_else_` | 20,000 | −0.25% |
| Apply 64 atoms | 12,000 | −0.46% |
| `f a + b * c ∷ d` | 2,000 | −2.12% |
| Nested conditionals | 2,000 | −0.65% |
| `if c then_else_ a b` | 2,000 | +0.31% |
| Same input with token construction | 2,000 | −0.41% |
| Repeated ternary delimiter | 1,000 | −0.75% |
| Incomplete joined opening | 3,000 | +0.45% |

These measurements cover the library entry points. Whole-file resolution
and downstream elaboration were outside the comparison.
