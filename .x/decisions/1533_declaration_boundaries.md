# Classify declaration boundaries with one cursor read

`ends_declaration` used two layout-aware kind checks and three raw kind
checks at the same position. Mixing these views suggested that closing
delimiters required special handling across a layout boundary. In fact,
`Cursor.kind` already returns `Lex.End` for a hidden token. Otherwise it
returns the raw kind. Match that result once and keep the existing spelling
check for `in`. The enclosing parser still consumes the delimiter.

## Checks against 5d7bcf076

A focused test checks two declarations separated by a semicolon inside a
let followed by a sibling. An incomplete `let x = y` before `)`, `}` or
`⦄` still reports `expected in` at the delimiter. A colon at the same
position still reports `unexpected token after a declaration`.

Extend the [module header comparison](1522_single_module_header_scan.md)
with five surrounding contexts, six declarations, four separators and
thirteen endings. All 11,240 serialized results matched byte for byte,
including 2,785 successful parses and 8,455 errors. The comparison covers
source bytes, tokens, lexical diagnostics, and concrete syntax or the
parser error token and message.

## Parser cost

On an Apple M5 Pro with OxCaml 5.4.0-ox9, repeat each input 1,000 times
and scan it once. Reuse those tokens for eight warmups, collect the major
heap, then time 200 calls to `Parse.parse` in process CPU seconds. Run
the original first in odd pairs and the candidate first in even pairs.
Both executables retained the tokens, produced the same syntax and
allocated the same bytes per parse.

| Input | Repeated text | Bytes per parse |
| --- | --- | ---: |
| Let | `f = let x = y in x\n` | 792,200 |
| Semicolon | `f = x; g = y\n` | 732,200 |
| Parenthesis | `module M (let x = y) where\n` | 932,112 |
| Layout | `f = x\ng = y\n` | 728,200 |

| Pair | Let before | After | Semicolon before | After | Parenthesis before | After | Layout before | After |
| ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| 1 | 0.150739 | 0.147729 | 0.119397 | 0.118242 | 0.127917 | 0.130671 | 0.114542 | 0.114046 |
| 2 | 0.164728 | 0.161475 | 0.128134 | 0.136301 | 0.140834 | 0.126932 | 0.118960 | 0.122006 |
| 3 | 0.164468 | 0.153386 | 0.134577 | 0.122514 | 0.145030 | 0.133790 | 0.127828 | 0.114839 |
| 4 | 0.163191 | 0.159265 | 0.131600 | 0.134963 | 0.142127 | 0.136713 | 0.123879 | 0.127796 |
| 5 | 0.149063 | 0.147450 | 0.119753 | 0.123452 | 0.127468 | 0.131066 | 0.114029 | 0.120737 |
| 6 | 0.148873 | 0.141302 | 0.126131 | 0.122032 | 0.134228 | 0.134979 | 0.118096 | 0.115372 |
| 7 | 0.156756 | 0.155403 | 0.127781 | 0.127895 | 0.140201 | 0.137972 | 0.124636 | 0.125911 |
| 8 | 0.167019 | 0.148327 | 0.126085 | 0.132684 | 0.142005 | 0.142163 | 0.121962 | 0.125030 |
| 9 | 0.163044 | 0.155481 | 0.135768 | 0.125716 | 0.141311 | 0.121067 | 0.129972 | 0.107036 |
| 10 | 0.158518 | 0.154621 | 0.134449 | 0.124412 | 0.146965 | 0.134439 | 0.124504 | 0.118369 |
| 11 | 0.149887 | 0.161326 | 0.119409 | 0.130422 | 0.126665 | 0.138755 | 0.113852 | 0.122320 |
| 12 | 0.172451 | 0.157143 | 0.130826 | 0.128271 | 0.148855 | 0.133334 | 0.129076 | 0.114659 |
| 13 | 0.162825 | 0.177607 | 0.133859 | 0.136510 | 0.161728 | 0.136549 | 0.126595 | 0.141066 |
| 14 | 0.185708 | 0.190644 | 0.137019 | 0.153809 | 0.131725 | 0.156317 | 0.145021 | 0.154175 |

The first seven pairs showed a 1.5% increase in median time for Layout.
The next seven showed a 3.4% decrease. Across all fourteen pairs the
medians fell by 4.6%, 1.1%, 4.5% and 2.3% respectively. The timing spread
limits conclusions about throughput. The reason to keep the change is
that a single layout rule now covers every delimiter.
