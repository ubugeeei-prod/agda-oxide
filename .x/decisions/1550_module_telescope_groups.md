# Read each local entry in a module telescope once

Both `(open N A)` and `(let x = y)` in a module telescope consume an opening
parenthesis, retain the keyword token, require a closing parenthesis and
continue with ordinary parameters. Share those steps. Keep the existing
lookahead for each keyword and the empty-let diagnostic inside the let case.

Appending to the accumulated telescope copied every earlier parameter on
each local entry. Instead, copy only the ordinary parameters immediately
before that entry, emit the entry, then continue parsing. Use tail recursion
modulo cons for both calls so a long sequence of groups does not accumulate
stack frames. The last group can keep its original list. This also covers
the common case with no local entries.

## Behavior against ce60bb23f

Extend the [declaration comparison](1533_declaration_boundaries.md) with
4,200 combinations of module forms, parameters, local entries and endings,
plus the following pinned Agda files.

| Fixture | Revision | Files |
| --- | --- | ---: |
| Agda test/Succeed and test/Fail | 3d04bacca8 | 3,646 |
| Standard library src | 2a5a0dec0a | 1,187 |
| Graded type theory | fbe73619ae | 470 |

All 20,743 serialized results matched byte for byte, including source,
token locations, syntax spans and diagnostics. Both versions parsed 8,503
inputs and rejected 12,238. The two remaining inputs, Agda's
`Issue1108-2.agda` and `Issue5801.agda`, exhausted parser resources in
both runs. These are parser outcomes, independent of type checking.

Vary the maximum depth from 0 through 10 and node limit from 0 through 64
on a mixed telescope, an empty let, a missing parenthesis and a nested
alias. The same 767 parses, 1,106 errors and 987 resource failures resulted.
With `OCAMLRUNPARAM=l=32768` and parser depth 16, 30,000 mixed groups
retained all 90,000 entries in order. The lexer token limit stopped a
40,000-group input before parsing.

## Native measurements

Apple M5 Pro, OxCaml 5.4.0-ox9, `-O3`. Plain uses 128 copies of
`(A : Set)` in `module M … where` followed by `f = x`. One adds
`(open N A) (x : T)`. Mixed repeats `(A : Set) (open N A) (let x = y)`
in the same wrapper. Real uses the pinned standard library's
`Tactic/RingSolver/NonReflective.agda`.

Scan once and reuse the token owner for every `Parse.parse` call. Compare
the preamble, header and declarations. Allocations below are rounded bytes
per parse. The intermediate trial retained groups in a reversed list and
folded them into the final result. It allocated an extra closure even on
Plain. Direct construction avoids the temporary groups.

| Input | Original | Reversed groups | Direct | Calls per process sample |
| --- | ---: | ---: | ---: | ---: |
| Plain | 69,880 | 69,912 | 69,880 | 3,000 |
| One | 73,984 | 74,040 | 73,960 | 3,000 |
| Mixed 32 | 128,248 | 56,856 | 53,752 | 600 |
| Mixed 128 | 1,395,449 | 225,049 | 212,729 | 100 |
| Mixed 512 | 19,735,296 | 897,824 | 848,640 | 10 |
| Real | 65,544 | 65,632 | 65,520 | 500 |

The first comparison used separate executables, eight warmups and a full
major collection. Alternate which executable starts each pair. CPU seconds
per batch varied substantially. The median increased 13.6% on Plain and
6.4% on One. The reversed-group trial took 0.103305, 0.104743, 0.021043,
0.013886, 0.005540 and 0.025157 seconds in input order in its single run.

| Pair | Plain old | New | One old | New | 32 old | New | 128 old | New | 512 old | New | Real old | New |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.111586 | 0.101429 | 0.103562 | 0.109498 | 0.022675 | 0.022574 | 0.020068 | 0.015393 | 0.019194 | 0.006221 | 0.026079 | 0.034443 |
| 2 | 0.121213 | 0.151139 | 0.123759 | 0.122350 | 0.028710 | 0.021185 | 0.025847 | 0.013750 | 0.024833 | 0.005417 | 0.033908 | 0.024770 |
| 3 | 0.151197 | 0.140022 | 0.152000 | 0.151128 | 0.028172 | 0.026344 | 0.024192 | 0.016418 | 0.023286 | 0.006817 | 0.032066 | 0.032971 |
| 4 | 0.111636 | 0.156867 | 0.112883 | 0.148402 | 0.023790 | 0.028051 | 0.022431 | 0.017722 | 0.023232 | 0.006616 | 0.032520 | 0.031719 |
| 5 | 0.155264 | 0.151905 | 0.160785 | 0.133654 | 0.033634 | 0.022993 | 0.027833 | 0.015430 | 0.025942 | 0.005986 | 0.036605 | 0.029437 |
| 6 | 0.142294 | 0.122086 | 0.140524 | 0.127170 | 0.029265 | 0.026065 | 0.023826 | 0.015960 | 0.023792 | 0.006124 | 0.033861 | 0.029743 |
| 7 | 0.133083 | 0.163235 | 0.125586 | 0.149456 | 0.025711 | 0.026581 | 0.023067 | 0.018025 | 0.023569 | 0.007778 | 0.031261 | 0.037417 |

To reduce scheduling skew, link both parsers into one process, use the
same tokens and alternate the starting parser across 30 short batches
per sample. Run 100, 100, 40, 10, 1 and 30 calls per batch respectively.
After eight warmups per variant, collect the major heap before each pair.
The table sums CPU seconds across each sample's 30 batches.

| Pair | Plain old | New | One old | New | 32 old | New | 128 old | New | 512 old | New | Real old | New |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.151119 | 0.150271 | 0.151800 | 0.152236 | 0.061795 | 0.054623 | 0.082133 | 0.052226 | 0.087753 | 0.023138 | 0.061412 | 0.061046 |
| 2 | 0.149706 | 0.151711 | 0.151863 | 0.152213 | 0.061184 | 0.054148 | 0.085986 | 0.055238 | 0.091250 | 0.022732 | 0.064190 | 0.064146 |
| 3 | 0.146029 | 0.146486 | 0.148587 | 0.152193 | 0.063799 | 0.056019 | 0.086152 | 0.055265 | 0.092446 | 0.022705 | 0.061297 | 0.061686 |
| 4 | 0.150074 | 0.151769 | 0.152457 | 0.152200 | 0.064712 | 0.057557 | 0.081761 | 0.053452 | 0.082288 | 0.022480 | 0.064147 | 0.063061 |
| 5 | 0.147666 | 0.148075 | 0.152884 | 0.153641 | 0.062779 | 0.054827 | 0.082287 | 0.053943 | 0.090908 | 0.022578 | 0.061760 | 0.062475 |
| 6 | 0.152784 | 0.153617 | 0.147882 | 0.149086 | 0.061662 | 0.054363 | 0.082787 | 0.054513 | 0.088614 | 0.022826 | 0.064255 | 0.064180 |
| 7 | 0.149048 | 0.148750 | 0.150816 | 0.151234 | 0.063410 | 0.056094 | 0.085027 | 0.053970 | 0.087088 | 0.022844 | 0.062510 | 0.063775 |

Median time rose 0.4% on Plain, 0.3% on One and 0.9% on Real. It fell
12.7%, 34.8% and 74.3% on the three mixed inputs. The benefit is removing
repeated prefix copies as the number of local entries grows.
