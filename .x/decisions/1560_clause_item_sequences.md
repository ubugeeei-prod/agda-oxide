# Share the separator rule for rewrite and using

The parser maintained separate nested loops for `rewrite p | q rewrite r`
and `using x ← u | y ← v using z ← w`. In both forms the first keyword
starts a nonempty sequence. Each later bar or repeated keyword requires
another item. Read that item before looking for its next separator. This
keeps the error at the offending token, including a missing item at EOF.
The using reader still checks the left arrow and splits the pattern from
the value. Keep `with` groups separate because they track group boundaries
and nesting depth.

Build the list in source order with tail recursion modulo cons. Passing
the keyword and reader explicitly avoids capturing them in a fresh closure
per sequence. A trial with a local recursive function allocated 80 extra
bytes per nonempty sequence relative to the selected implementation.

## Checks against 19627c030

After the [token storage change](1548_lex_boundaries.md), the unchanged
parser reproduced all 20,743 serialized results from the
[module telescope comparison](1550_module_telescope_groups.md), including
5,303 upstream Agda files. Add 6,720 combinations of four clause prefixes,
six initial groups, seven separators, eight items and five endings.
Before and after the parser change, all 27,463 results matched byte for
byte across source, token locations, syntax and diagnostics. There were
9,047 successful parses, 18,414 errors and two resource-limit outcomes.

Vary depth from 0 through 10 and nodes from 0 through 64 on six clauses
covering mixed separators, malformed items, inline rewrites and using
before with. Both builds returned 900 successes, 1,416 identical errors and
1,974 resource failures. With `OCAMLRUNPARAM=l=32768` and parser depth 8,
the new parser kept the original token owner and strictly increasing token
indices for 100,000 rewrites and, separately, 100,000 using bindings.

## Native comparison

Apple M5 Pro, OxCaml 5.4.0-ox9, `-O3`. Reuse the scanned tokens across calls
to `Parse.parse` and check the preamble, header and declarations. Plain and
Short repeat their clause on 1,000 lines. Bars, Keywords and Using contain
2,048 items each in one clause ending in `= x`. Real is the pinned standard
library's `Data/Nat/DivMod/Core.agda`.

| Input | Clause or sequence | Bytes before | Bytes after | Calls per batch |
| --- | --- | ---: | ---: | ---: |
| Plain | `f x = x` | 544,201 | 544,201 | 10 |
| Short | `f x rewrite p x using y ← x = y` | 1,580,201 | 1,532,201 | 4 |
| Bars | `rewrite p \| p …` | 410,169 | 361,017 | 12 |
| Keywords | `rewrite p rewrite p …` | 410,169 | 361,017 | 12 |
| Using | `using y ← x \| y ← x …` | 1,344,057 | 1,294,905 | 6 |
| Real | Standard library | 382,240 | 381,736 | 15 |

The allocation columns give rounded bytes per parse. Each sequence saves
one 24-byte list cell per item. For timing, link both parsers into one
process, warm each eight times, then collect the major heap before each
pair. Alternate which parser runs first across 30 batches per pair. The
table reports total CPU seconds for those 30 batches.

| Pair | Plain old | New | Short old | New | Bars old | New | Keywords old | New | Using old | New | Real old | New |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.105350 | 0.105309 | 0.136275 | 0.135779 | 0.093560 | 0.093404 | 0.134070 | 0.133040 | 0.128183 | 0.122846 | 0.118697 | 0.118430 |
| 2 | 0.105520 | 0.105196 | 0.131679 | 0.133536 | 0.092474 | 0.092355 | 0.133634 | 0.132885 | 0.129863 | 0.123121 | 0.131055 | 0.130523 |
| 3 | 0.102734 | 0.103517 | 0.137142 | 0.136822 | 0.092105 | 0.092341 | 0.129357 | 0.129951 | 0.126312 | 0.122115 | 0.157588 | 0.155476 |
| 4 | 0.102911 | 0.104643 | 0.131744 | 0.131683 | 0.091310 | 0.091148 | 0.129530 | 0.127520 | 0.129491 | 0.123991 | 0.157509 | 0.157479 |
| 5 | 0.104081 | 0.104111 | 0.129662 | 0.129689 | 0.093974 | 0.093922 | 0.128346 | 0.126958 | 0.126831 | 0.122674 | 0.155571 | 0.154557 |
| 6 | 0.103316 | 0.103905 | 0.130118 | 0.130241 | 0.092267 | 0.092341 | 0.127842 | 0.127037 | 0.125676 | 0.120423 | 0.168267 | 0.167600 |
| 7 | 0.104963 | 0.105082 | 0.132578 | 0.132529 | 0.094414 | 0.092845 | 0.131771 | 0.131179 | 0.122762 | 0.118582 | 0.166329 | 0.165960 |

Median CPU time increased 0.5% on Plain, 0.6% on Short and 0.3% on
Keywords. It fell 0.1% on Bars, 3.3% on Using and 1.3% on Real. These
small and mixed changes support keeping the shared grammar and lower
allocation without claiming a general throughput improvement.
