# Reject negative S-expression limits before parsing

On `dfdf8b07c`, `Sexp.parse ~max_depth:(-1) "(())"` succeeded and
`Sexp.parse_many ~max_values:min_int "a b c"` returned three atoms.
The counters start at zero and test equality before each increment.
They never reach a negative limit.

The [bounded model](1292_sexp_limits_and_quoted_atoms.md) takes natural
numbers. Check that precondition once in `parse_many`, which also serves
`parse`. Raise `Invalid_argument` even for empty or malformed input.
Keep zero valid. A zero depth permits atoms, and a zero value budget
permits empty or comment-only files. Exceeding a valid limit still raises
`Resource_exhausted`.

The new regression case failed on the previous implementation. The
native parser and dependency policy suites pass with the guard. Both
Agda checkers accept the unchanged model. Mapping signed arguments to
its natural-number domain remains an executable check.

## Cost

Compare both implementations in one native process with pinned OxCaml
5.4.0-ox9, `-g -O3`, on Apple M5 Pro. Parse the same immutable input to
fresh values, compare trees outside timing, alternate order and discard
two warm-up pairs. The table gives median paired CPU time changes over
11 pairs. Reverse the link order for the repeat. Allocation agreed in
every pair.

| Input | Calls per batch | First | Repeat |
| --- | ---: | ---: | ---: |
| `parse_many` on `lib/sexp/dune` | 2,500 | +1.69% | −0.76% |
| `parse_many` on `.x/verify/dune` | 120 | −1.33% | +0.03% |
| `parse` on a 61-byte dependency report | 12,500 | −0.07% | −3.78% |

The token loop is unchanged. These measurements do not establish a
consistent speed change.
