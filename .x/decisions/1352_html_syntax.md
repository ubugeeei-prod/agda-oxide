# Markup in Agda: `html⟦ … ⟧` under `--html-syntax`

The owner wants JSX in Agda for the UI library of
[decision 1332](1332_typed_declarative_ui.md). A view written with the
constructors of `ui.core` is correct but hard to read. Agda's mixfix
operators in `ui.agdax` come closer, but tags still need delimiters that
Agda can parse. This record adds an Ag2O syntax extension that reads markup
and elaborates it to the same terms that `ui.core_examples` writes by hand:

```agda
{-# OPTIONS --safe --without-K --html-syntax #-}

counter : ClientView
counter = do
  count ← signal 0
  return html⟦
    <div class="counter">
      <p>Count: {decimal <$> observe count}</p>
      <button onClick={modify count suc}>Increment</button>
    </div>
  ⟧
```

## The option

`--html-syntax` is Ag2O's own option, not Agda's. Only a leading `OPTIONS`
pragma can name it, and the lexer reads it from there. A pragma counts as
leading when nothing but trivia and other pragmas comes before it. In
`Pragmas.file_options`, the elaborator removes the word from a file's leading
`OPTIONS` words before `Options.apply`, because the option changes nothing
else. A library file's `flags:` or a later pragma that names it still gets
Agda's `[OptionError] Unrecognized option`. The option is neither infective
nor coinfective. A module with markup can import any module, and any module
can import it. Interfaces do not record it.

Without the option, `html⟦` is one ordinary name token, as in Agda 2.8.0. Every
file without the option lexes, parses, and checks exactly as before. The
existing parity suites cover such files. Pinned Agda cannot read a file that
uses markup. The cases live in `.x/fixtures/html_syntax/`, which the proof
inventory skips (`Inventory.files` ignores `.x/fixtures`). They also stay out
of `owned/`, which the oracle, the dumps, and the JavaScript rules read.

## The lexing mode

Under the option, a word that starts with `html⟦` opens markup. The lexer
keeps a stack of frames, innermost first, bounded by the nesting limit:

| Frame | Scanner | Tokens |
| --- | --- | --- |
| `Block` | between tags | `Markup_text`, `<` (`Tag_open`), `</` (`End_tag_open`), `{`, `{- … -}`, `⟧` (`Markup_close`) |
| `Tag` | inside `<…>` | blanks, names (`Name`), `=`, strings (`String`), `{`, `>` (`Tag_close`), `/>` (`Self_close`) |
| `Splice` | between `{` and `}` | ordinary Agda; braces nest, and a nested `html⟦` opens markup again |
| `Element` | an element that a splice starts with | as `Block`, until its outermost element closes |

A splice whose first token is `<` and a letter holds one element, as in
`fallback={<p>Loading…</p>}`. A `⟧` between tags closes the innermost block
and every frame it opened. A line comment inside text is text. An unclosed
block or splice is the lexical diagnostic `Unterminated_markup` or
`Unterminated_splice`, which starts at the opening token. A delimiter that
starts nothing inside a tag is an `Invalid` token with `Invalid_markup`.
`Lex.literal` reads a `Markup_text` token as JSX reads text. Every line but
the first loses its leading blanks, every line but the last loses its
trailing blanks, lines left empty are dropped, and the rest are joined by
spaces. The tokens still tile the source, and the existing lossless and
tiling tests now also generate markup sources.

### How the mode fits the model

`lex.agda` modelled the scanner as `Scan` (`begin : ℕ → S`) and `Loop`
(`step : ℕ → ℕ`), where how a token starts depends only on its position. With
markup, the scanner that a token starts with depends on the frames that the
earlier tokens left. The new `Moded-loop` takes any state `M`, a step
`M → ℕ → ℕ`, and any change of state after a token. It proves the tiling for
all of them. `Markup` models `scan_content`, `scan_tag`, and the opening of
`html⟦` with the primitives of `Branches`, and proves that every branch moves
forward within the source. `markup-lossless` then holds for every source,
every decoder with the `utf8.agda` contract, and every way of keeping the
frames. The existing theorems and their statements are unchanged. The
section is appended after the work of the proof lane. As elsewhere in
`lex.agda`, this is a model of the branches, not a refinement proof.

## The concrete tree

`Concrete.Html of markup` is an atom from `html⟦` to `⟧`. A `markup` node
keeps its first and last token and one of four forms:

- `Html_element { tag; attributes; children }`, with `children = None` for
  `<t … />`;
- `Html_text`, holding the text token;
- `Html_splice`, holding the expression between the braces;
- `Html_nested`, holding an element in braces.

An attribute value is a string token or a braced node. The tree stores
token indices only. Text that JSX reads as empty is dropped. Markup has no
layout: while it is parsed, the cursor's indent is zero, so a tag at any
column belongs to the block. A splice's own `do` or `let` blocks still follow
their columns. The lossless dump renders every node with its byte range.

The parser reports, each at one token:

| Input | Diagnostic |
| --- | --- |
| `<p>…</span>` | `closing tag </span> does not match <p> at line L, column C`, at `span` |
| `<div>…⟧` | `element <div> is not closed: expected </div>`, at `div` |
| `{}` | `expected an expression between { and }` |
| two roots | `html⟦ … ⟧ holds one element: wrap these nodes in one element` |
| `html⟦⟧` | `html⟦ ⟧ needs an element between its brackets` |

## Desugaring

`Operators.html` sits beside `Operators.idiom` and builds a `Mixfix` tree.
Like `pure` and `_<*>_` for idiom brackets, every name is resolved
unqualified in the scope of the use. A missing name is reported as
`element must be in scope to use html syntax` at the markup token that needs
it. Each call is placed at a markup token: an element at its `<`, an
attribute at its name, text at its token. So a type error points into the
markup, and navigation records the written tags and attributes.

| Markup | Term |
| --- | --- |
| `<t a="s" b={e} onX={h}>c₁ … cₙ</t>`, `t` lowercase | `element t (attr a (constant "s") ∷ attr b (e) ∷ []) (react X′ (h) ∷ []) (c₁ ∷ … ∷ cₙ ∷ [])` |
| `<t … />` | `void t (props) (handlers)` |
| text | `text "…"`, with JSX whitespace |
| `{e}` as a child | `show (e)` |
| `{<t …>…</t>}` | the element |
| `<Suspense fallback={f}>c</Suspense>` | `suspense (f) (c)` |
| `<ErrorBoundary fallback={f}>c</ErrorBoundary>` | `catch (f) (c)` |
| `<C x={e} y="s"/>`, `C` capitalized | `nested (C (e) "s")`, values in source order |

Lists use the `[]` and `_∷_` in scope. In `ui.core` these are overloaded
for `Props` and `Children`, and the handler lists are ordinary `List`s.
Attribute names are the
constructor names of `ui.html.Attr`, except for this small table:
`className` ↦ `class`, `tabindex`/`tabIndex` ↦ `tab-index`, and `type` ↦
`button-type` on `button` and `input-type` on `input`. The events are
`onClick` ↦ `click`, `onInput` ↦ `input-event`, `onKeyDown` ↦ `keydown`, and
`onFocus` ↦ `focus`. Any other attribute or `onX` name is used verbatim, so
the checker reports it as not in scope.

A boundary takes exactly one attribute, `fallback={…}`, and exactly one
child. More than one child is refused: wrap the children in one element.
A component takes no children, and a string value is passed as a string
rather than as `constant`.

When checking markup against an expected type fails with `… mayWait …
!=< … ready …`, the message adds `This expression depends on an asynchronous
signal. Consider wrapping it in <Suspense>.`. When an error row that names
an error meets the empty row `(faults false false false)`, it adds `This
expression may fail. Consider wrapping it in <ErrorBoundary>.`
([decision 1369](1369_typed_error_rows.md)).
The hint reads the message of the error that the check raises. The unifier
is unchanged.

## Evidence

- Unit tests: `lex_test.ml` covers the option on and off, every token kind,
  nesting in splices, comments, JSX text, the leading-pragma rule,
  diagnostic offsets, and the nesting bound. `grammar_test.ml` covers trees,
  attribute values that are elements, and every diagnostic above with its
  token. `parse_test.ml` covers a multiline block inside a `do`.
  `lossless_dump_test.ml` adds markup to the random-byte tiling property and
  the parsed-program spelling property, and checks a markup dump.
- Owned cases in `.x/fixtures/html_syntax/` run in `html_syntax_test`
  against `lib/agda/ui` with `--safe`. `counter` and `profile` are accepted:
  `profile` has `<ErrorBoundary>` around `<Suspense>` over an asynchronous
  signal, with element fallbacks and a component. Seven cases are rejected
  at checked positions: a mismatched tag, an unclosed element, an unclosed
  splice, a missing `<Suspense>`, a missing `<ErrorBoundary>`, a name out of
  scope, and markup without the option.
- `lex.agda` checks with pinned Agda 2.8.0.
- [Markup lexing](../bench/history/2026_12_14_markup_lexing/README.md): on
  ordinary sources the first version's mode check cost about 3.5% of lexing
  time at the median. The lexer now runs `scan_agda` alone once the leading
  pragmas have not enabled markup. In interleaved rounds it is within noise
  of the lexer before markup
  ([specialised](../bench/history/2026_12_14_markup_lexing_specialised/README.md)).

## Open questions

- Spread attributes and qualified tags such as `<M.C/>` are not supported.
  Each is a diagnostic or an ordinary scope error.
- The boundary hints are chosen by the text of the type error. A typed
  check of the expected availability would be sturdier.

## Amended: handlers read their payload

The first version elaborated `onX={h}` to `on X′ (λ _ → h)`, so a handler
could not read the event's payload. `ui.core` now has
`Reaction R e`, the type of what a handler of the event `e` is given:
`Action R ⊤` for `click` and `focus`, and `P → Action R ⊤` for `keydown` and
`input-event`. `react e h` builds the handler. The markup now elaborates to
`react X′ (h)`, so `onClick={modify count suc}` and `onInput={set query}`
both check. `onInput={λ _ → a}` ignores the text.

An instance class `Respond R P X` was tried first, with one instance for
actions and one for functions, and a class `Watch` that would observe a cell
bound to an attribute. Both failed in the first trial with
`[InstanceNoCandidate]`, in pinned Agda and in Ag2O alike. That trial was
first read as a checker gap, but it was not one. The trial imported
`handle` and `watch` from `ui.core Backend` with a `using` list that left out
the instances, so no candidate was in scope. With the instances imported,
both checkers accept both classes. Through a module application such as
`open import M B using (watch)`, both checkers reject the use without its
instances. The only difference is cosmetic: Ag2O's message prints the
class's still unsolved universe level, where Agda does not.

The check used two files. `watch_param.agda` is `module watch_param (B : Set)
where` with `data Signal (R : Set → Set) (A : Set) : Set₁` (constructors
`observe : R A → Signal R A` and `constant`). It also has
`record Watch (R : Set → Set) (A : Set) {x : Level} (X : Set x)` with the field
`watched : X → Signal R A`, the instances `watch-signal` and
`watch-cell : Watch R A (R A)`, and
`watch : ⦃ Watch R A X ⦄ → X → Signal R A`. The user file declares
`data Nat : Set where zero : Nat`, opens `watch_param Nat` with
`using (Signal; watch)`, and inside `module _ {R} (cell : R Nat)` defines
`use = watch cell`. `agda watch_param_missing.agda` exits 42 with
`[InstanceNoCandidate]`. `ag2o check --safe --include . watch_param_missing.agda`
exits 1 with `No instance of type Watch Nat R Nat (_25 R cell) (R Nat)`.
With `watch-signal; watch-cell` added to the `using` list, both exit 0.

`Reaction` is still the better encoding for markup. The desugaring cannot
import instances, and each module that uses markup would have to list them.
`Reaction` computes the expected type of `h` from the event constructor that
the markup always writes, so nothing needs importing. For the same reason, a
cell bound to an attribute is written `value={observe query}`.

`debounce n s` is `async s (λ a → delay n >> done a)`. It relies on `async`
keeping only the latest run. Both checkers accept the hand-written
`search` in `ui.core_examples`, and Ag2O accepts its markup in
`.x/fixtures/html_syntax/accept/search.agda`.

## Amended: fragments, references and bare attributes

- **Fragments.** `<>…</>` is an `Html_fragment` node. A fragment among
  children spreads its children into the parent's list, and fragments nest.
  Where one view is expected (the root, a boundary's child or fallback, or a
  splice), a fragment must hold exactly one node after spreading: `ui.core`
  has no view of several nodes without an element. Otherwise the elaborator
  reports `this fragment needs exactly one child here` at its `<`. A splice
  that starts with `<>` holds a fragment, as one that starts with `<t` holds
  an element. An unclosed fragment is
  `fragment <> is not closed: expected </>`, and `</p>` that closes `<>` is a
  mismatched tag.
- **Character references.** `Lex.literal` decodes `&amp;`, `&lt;`, `&gt;`,
  `&quot;`, `&apos;`, `&nbsp;`, `&#N;` and `&#xH;` in text before it trims
  blanks, as Babel does. Any other `&`, an unknown name, or an invalid code
  point, including `&#0;`, stays as written. Attribute strings are Agda
  string literals and keep Agda's escapes.
- **Bare attributes.** `<button disabled>` elaborates to
  `attr disabled (constant true)`, with `true` resolved in scope like the
  other names. The attribute's type decides whether that checks:
  `ui.html` gives `hidden`, `disabled` and `aria-*` flags the type `Bool`, and
  `true` for any other type is a type error. In a component, a bare
  attribute passes `true`. A bare handler is refused, because a handler needs
  an expression.
- **Highlighting.** The language server's semantic tokens color a tag name
  after `<` or `</` as a type and an attribute name as a property. They read
  only the tokens, so markup keeps its colors past a checking error. Names in
  a splice inside a tag stay Agda names.

The accept case `fragments.agda` and the reject case `fragment_root.agda`
in `.x/fixtures/html_syntax/` cover these.

## Amended: the formatter indents markup

`ag2o fmt` indents the lines of each `html⟦ … ⟧` by structure. A line starts
two columns per level right of the line that holds `html⟦`: the root one
level in, each child one more, a closing tag at its element's level, an
attribute on a later line of its tag one level deeper than the tag, and `⟧`
at the `html⟦` line's level. Only blanks after a line end change. Trailing
blanks in markup text are removed. JSX drops the blanks around every line
break inside text, so each text means the same before and after. The tests
compare the `Lex.literal` value of every text token. Lines inside a splice and
inside a comment keep their bytes, because a splice is Agda with its own layout.
A block that a splice of another block holds keeps its layout. The
markup section of `fmt.agda` models markup as lines that carry their levels.
It proves that indentation is idempotent, keeps the ink of every line, and
leaves kept lines alone. It also proves that respacing a text's later lines
leaves the JSX reading unchanged, and that removing trailing blanks is
idempotent. The model's byte bounds, at most one added byte and only blanks
deleted, hold for sources without markup.

## Amended: keyed lists

`<For each={s} key={f} by={eq}>{g}</For>` elaborates to `for (eq) (f) (s) (g)`,
the keyed list view of `ui.core`. It takes exactly these three braced
attributes and one splice child, the function that renders an item. Anything
else is reported at the tag. The name `for` is resolved in scope like the
others. The item function usually returns a nested
`html⟦ … ⟧`. `ui.keyed.keeps-nodes` proves that a key present in both the
old and the new list keeps its node. The accept case `todos.agda` and the
reject case `for_without_key.agda` cover the syntax.

