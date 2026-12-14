# Proposal: decide the future of the text libraries no production code uses

Status: proposed. Nothing is removed until the project owner decides.

## What no production code reaches

On `main` after `94db750c`, a repository-wide search of `.ml` files outside
each library's own directory and its `_test.ml` files finds no caller for:

| Library | Operations without a production caller |
| --- | --- |
| `agx-text` ([`lib/text`](../../lib/text/text.mli)) | every operation of `Text`; only `Intern.intern_text` takes a `Text.slice` |
| `agx-text-inline` ([`lib/text_inline`](../../lib/text_inline/inline.mli)) | every operation of `Inline`; no `dune` file outside the library names the package |
| `agx-text-build` | `Build.capacity` |
| `agx-text-index` | `Index.lines`, `Index.byte_offset` |
| `agx-text-intern` | `Intern.retained_bytes`, `Intern.intern_text`, `Intern.same` |

The only `dune` file outside `lib/text` that names `agx-text` is
`lib/text_intern`, for `Intern.intern_text`. `agx-text.unicode`, the
Unicode tables below `lib/text/unicode`, *is* used by the lexer and must
stay whatever is decided for `Text`.

Each of these libraries carries a colocated safe specification. `text.agda`
and `inline.agda` are proof work in their own right: decision
[`1298`](1298_text_boundaries_and_cursor.md) proved the boundary test and the
cursor loop of `Text`, and [`0370`](0370_inline_word_injectivity.md) proved
the inline word injective. `Inline.t` is also the repository's worked
example of an abstract layout kind: [`AGENTS.md`](../../AGENTS.md) and
[`0201`](0201_oxcaml_layouts_and_interfaces.md) cite it.

## The cost of keeping them

* Every `./x check` builds, tests, and proves them.
* A reader of `lib/README.md` cannot tell a primitive the checker relies on
  from one that is only exercised by its own tests.
* Their interfaces evolve only when someone refactors them, so they drift
  from the conventions the used libraries follow.

## Options

1. **Keep and label.** Leave the code and proofs. Mark the libraries in
   `lib/README.md` as reusable primitives without a production caller, so
   that changes to them are not mistaken for checker work.
2. **Adopt.** Give each a caller where it fits: `Text` for the language
   server's UTF-8 document text, `Inline` for short names in the
   elaborator's tables. Measure each adoption on the hot path first; adopt
   only where it is no slower.
3. **Retire the unused operations only.** Remove `Build.capacity`,
   `Index.lines`, `Index.byte_offset`, `Intern.retained_bytes`,
   `Intern.intern_text`, and `Intern.same`, with their tests and the parts
   of the specifications that describe them. Keep `Text` and `Inline` under
   option 1.
4. **Retire the libraries.** Remove `agx-text` (keeping `agx-text.unicode`)
   and `agx-text-inline` with their specifications, and move the worked
   example in `AGENTS.md` to a used unboxed type.

## Recommendation

Option 1 now, and option 3 for the six unused operations once the proof
lanes working on `lib/` are idle, because removing an operation also edits
its specification. Revisit option 2 or 4 for `Text` and `Inline` when the
language server or the elaborator next changes its text representation.

## Open questions

* Is `Text`'s validated-text type the intended representation for language
  server documents, as its interface suggests?
* Should `AGENTS.md` keep citing a library without a production caller as
  the example of an abstract layout kind?
