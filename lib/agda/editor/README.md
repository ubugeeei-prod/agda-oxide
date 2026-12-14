# Editor

`ag2o-editor` is the pure core of a code editor for the browser: the text of
a document, its line index, and the edits applied to it. The host page owns
input, rendering and the language server; it calls the core compiled by
`ag2o build --target js` (and later Wasm GC).
[Decision 1362](../../../.x/decisions/1362_agda_code_editor.md) records the
design, the sources it follows, and the measurements that chose it.

| Module | Contents |
| --- | --- |
| `editor.list_facts` | Facts about `take`, `drop`, lengths and the order of naturals |
| `editor.units` | UTF-16 code units of a string, line breaks, measuring a string once, and searching its break offsets |
| `editor.rope` | The text: a persistent height-balanced tree of pieces of host strings, with its line index |
| `editor.change` | The change algebra on the list model: edits, composition, inversion and position mapping |
| `editor.edit` | Steps that replace a range of a rope, transactions of several steps, and their undo |
| `editor.rows` | Visual rows of wrapped text as a monoid summary that a tree can cache per node |
| `editor.selection` | Ranges with an anchor and a head, offset mapping with a bias, sorting and merging |
| `editor.document` | A document's text, selections and undo history, and the commands the host calls |
| `editor.host` | The functions the host page calls, as top-level definitions that `ag2o build` exports |
| `editor.examples` | Editing sessions evaluated by both checkers: multi-cursor typing, grouping, undo, redo, deletion, movement |

## The text

A document is a `Rope`: an AVL tree whose leaves are pieces of host strings,
as in a piece table, and whose nodes cache their length in UTF-16 code units
and their number of line breaks. Concatenation is the join of Blelloch,
Ferizovic and Sun without a middle key; `split` and `replace` are built from
it. A piece never copies text: safe Agda can make strings but cannot relate
the characters of a new string to old ones, so every byte the editor shows is
a slice of a string the host supplied, which the host reads back with
`String.prototype.slice`.

The host passes a file as chunks of at most 1024 code units and 64 lines,
cut at line ends and never inside a surrogate pair. Each chunk is measured
once (its length and the offsets of its breaks); later operations only
compare offsets.

## Theorems

`flatten` is the list of code units a rope stands for, and `Valid` says that
every cache agrees with the children and every piece lies within its
measured string.

| Name | Statement |
| --- | --- |
| `size-correct`, `breaks-correct` | The caches are the length and the number of breaks of the text |
| `concat-keeps` | `l ⊕ r` is valid and stands for `flatten l ++ flatten r` |
| `split-splits` | `split i r` gives `take i` and `drop i` of the text, both valid |
| `replace-keeps` | `replace i n ins r` gives `take i t ++ flatten ins ++ drop n (drop i t)` and the removed `take n (drop i t)` |
| `of-string-keeps`, `of-strings-keeps` | A rope built from host strings stands for their code units |
| `line-start-correct` | `line-start j r` is the offset just after the j-th break |
| `line-of-correct` | `line-of i r` is the number of breaks before offset i |
| `measure-correct` | Measuring a string gives the length and break offsets of its code units |
| `count-range-correct`, `nth-end-correct` | Searching the break offsets of a string agrees with counting its units |

The change algebra and its refinement by ropes:

| Name | Statement |
| --- | --- |
| `apply₁-invert`, `apply-invert` | Applying the inverse of an applied change restores the text |
| `apply-compose` | Applying `c ∙ᶜ d` applies `c`, then `d` |
| `invert-compose`, `invert-invert` | Inversion reverses composition and is an involution |
| `compose-assoc`, `compose-identityˡ`, `compose-identityʳ` | Changes form a monoid under composition |
| `perform-refines` | A performed step is the edit of `editor.change` on the code units |
| `undo-perform` | Undoing a performed step restores the text |
| `undo-perform-all` | Undoing a transaction restores the text it started from |

Commands keep the stack flat: every loop over cursors or steps is a self
tail call, which the JavaScript backend turns into a loop, so a transaction
of ten thousand cursors does not grow the JavaScript stack. A `with` compiles
to a separate function, so a loop that used one would be mutual recursion;
the loops make their decisions in non-recursive helpers instead. Consecutive
typing or deletion within 500 ms joins one undo entry. The host passes the
time with each command.

`editor.rows` proves that its summaries form a monoid (`combine-assoc`,
`combine-identityˡ`, `combine-identityʳ`). It also proves that summarizing a
concatenation combines the summaries of the parts (`summary-++`), and that
the summary's row count equals scanning the lines (`rows-correct`). The rope
does not cache it yet.

Balance is not proved: heights only steer the cost of operations, never
their results. The measurements record the heights reached.
