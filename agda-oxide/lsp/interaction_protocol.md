# The `ag2o/` protocol extension

`ag2o lsp` speaks standard LSP 3.17 over standard input and output. This
document specifies the requests, notifications, and commands it adds for
interactive proof development: goals and their contexts, an infoview at the
cursor, Agda's interactive commands, and the Unicode input table. Every
editor client (VS Code, Neovim, Emacs, Helix, Zed) uses the same messages.

The extension never changes what counts as checked. `ag2o check` still fails
on every unresolved goal. Goals are an editor view of an incomplete document.

Status markers: **implemented** features are advertised and tested;
**specified** features have a fixed shape but are not served yet; **planned**
features have no fixed shape yet. Clients must feature-detect through the
capabilities below rather than the status in this file.

## Conventions

- Positions and ranges are standard LSP: zero-based lines and UTF-16 code
  unit columns.
- Goal ids are strings. They are stable for one document version and carry
  no meaning across versions. Clients must not parse them.
- A request naming a document that is not open fails with `-32602`.
  A request whose work exceeds a server budget fails with `-32001`.
- Every field not marked optional (`?`) is always present.
- Requests answer for the latest version the server has received. Each reply
  states that `version`; a client discards replies for older versions.

## Capabilities

The `initialize` result carries the extension under
`capabilities.experimental.ag2o`:

```json
{
  "version": 1,
  "infoview": true,
  "abbreviations": true,
  "commands": ["ag2o.give", "ag2o.refine", "ag2o.inferType", "…"]
}
```

| Field | Meaning |
| --- | --- |
| `version` | The protocol version, `1`. A client that does not know a version should disable the extension. Compatible additions do not change it. |
| `infoview` | `ag2o/goals`, `ag2o/infoview`, and the `ag2o/didCheck` notification are served. |
| `spans` | Displays of goals, their contexts and query commands carry `spans`. |
| `hoverInfo` | `ag2o/hoverInfo` is served. |
| `explore` | Displays carry `term` handles and `ag2o/explore` is served. |
| `goalDiffs` | A goal of `ag2o/goals` carries `previous`, the type the goal with the same number had in the previous goal list of the document, when that type differs. |
| `suggest` | `ag2o/suggest` and `ag2o/explain` are served. They answer only when the client configured a provider, as `agda-oxide/suggest/README.md` describes. |
| `synthesis` | `ag2o/fills`, the `ag2o.auto` and `ag2o.solveOne` commands, fill quick fixes, and completion inside goals are served. |
| `abbreviations` | `ag2o/abbreviations` is served. |
| `commands` | The `workspace/executeCommand` names below that the server executes. The same list appears in `executeCommandProvider.commands`. |

Further boolean members announce the extensions listed at the end of this
document. Absent means unsupported.

## Values

### `Display`

Text the checker printed, with optional semantic spans.

```ts
type Display = {
  text: string;
  spans?: Span[];
};

type Span = {
  start: number; // UTF-16 offset into `text`, inclusive
  end: number;   // UTF-16 offset into `text`, exclusive
  kind: "name" | "constructor" | "function" | "postulate" | "datatype"
      | "record" | "field" | "bound" | "meta" | "keyword" | "literal";
  definition?: Location; // standard LSP Location of the declaration
};
```

Spans are sorted by `start` and do not overlap. A client that ignores spans
still shows correct text.

With `spans` (implemented), every `Display` printed from a term carries a
span per printed atom: the goal types, context types and values, `previous`,
and the results of `ag2o.goalTypeAndContext`, `ag2o.inferType` and
`ag2o.normalize` (whose goal buffer keeps the spans of the types it joins).
Kinds are `datatype`, `record`, `constructor`, `field`, `postulate`,
`function` (also primitives and macros), `bound` (a variable),
`meta` (another goal, printed `?n`, or a metavariable), `keyword` (a sort
such as `Set₁`) and `literal`. Each part of a mixfix operator is its own
span. A name declared in a source has `definition`: the document itself,
another open document or local file, or an embedded builtin module under
the `agx-builtin:` scheme (see `agx/virtualDocument`). Variables have no
`definition`. Plain messages, such as the reason a goal was not reached,
and the infoview's `term` type have no spans yet.

Printed terms omit the hidden and instance arguments that the head's type
declares, as Agda does by default: `P n`, not `P {Nat} n`.

### `Goal`

```ts
type Goal = {
  id: string;
  range: Range;            // the whole `?` or `{! … !}` in the document
  type: Display;           // the goal's expected type
  context: ContextEntry[]; // outermost first, as Agda's goal buffer lists them reversed
  previous?: Display;      // with `goalDiffs`: the type this goal number had before
  constraints?: Display[];
  boundary?: Display[];    // Cubical faces the goal must agree with, if any (implemented)
  contents?: string;       // the text between `{!` and `!}`, trimmed
};

type ContextEntry = {
  name: string;
  type: Display;
  value?: Display;         // the definition of a let-bound entry
  kind: "local" | "letBound" | "module";
  hidden?: boolean;        // true for inaccessible or generated names
};
```

`boundary` (implemented) lists the faces a goal under a path lambda must
agree with, as Agda's goal buffer prints them: `i = i0 ⊢ y`, faces at `i0`
first. In the editor check, an equation between an open goal and its value
at a face waits rather than stopping the check, so later goals are still
reached. A variable the clause does not bind, such as an inserted hidden
argument, is shown by its binder's name (`A`, `x`), marked `hidden`, and a
path type over a constant line is shown as `x ≡ y`, as Agda shows them.

`context` lists entries in binding order: the first entry is the outermost
variable. Agda's Emacs mode prints the same entries innermost first; clients
choose their own order.

## Requests

### `ag2o/goals` — implemented

Params `{ textDocument: { uri } }`. Result:

```ts
{ version: number; goals: Goal[] }
```

Every interaction point (`?` and `{! … !}`) of the latest checked version, in
source order. A goal whose declaration the checker could not reach (because
an earlier error stopped it) is still listed, with the type text
`?` and an empty context; its `constraints` explain why.

The types and contexts come from an editor-only check of the same version,
with the same imports as the published diagnostics, in which each goal stays
open as a frozen metavariable so the checker continues past it. Types are
printed after the whole check, with every metavariable it solved; another
goal is printed as `?n`. The published diagnostics still report each goal as
the error `unsolved goal`. `goalCount` in `ag2o/didCheck` counts the
interaction points of the version.

### `ag2o/infoview` — implemented

Params `{ textDocument: { uri }, position }`. Result:

```ts
{
  version: number;
  goal?: Goal;                              // the goal containing the position
  term?: { range: Range; type: Display };   // expression at the cursor, if typed
  diagnostics: Diagnostic[];                // published diagnostics at the position
  messages: { severity: number; text: string }[];
}
```

A cursor at either end of a goal's range is inside it. `term` is the
innermost resolved name at the cursor that has a printed type. `diagnostics`
are those of the last `publishDiagnostics` whose range contains the
position. `messages` carries checker output that is not tied to a range,
such as an error in an imported file; `severity` uses LSP's
`DiagnosticSeverity` numbers.

### `ag2o/abbreviations` — implemented

No params. Result:

```ts
{ leader: "\\"; abbreviations: { [key: string]: string } }
```

Each key is typed after the leader and replaced by its value. This is the
first translation of Agda 2.8.0's `agda-input-translations`
(`src/data/emacs-mode/agda-input.el`), followed by an owned subset of the
Emacs TeX names Agda inherits (`lambda`, `neg`, `_1`, …). The result also carries the full
candidate lists as `candidates: { [key: string]: string[] }` for clients
that cycle through alternatives (an extension of the original sketch).
The same table is the library `agda-oxide/input/`, which also renders it as
JSON for editors that cannot send custom requests.

### `ag2o/fills` — implemented

Params `{ textDocument: { uri }, position }`. Result:

```ts
{
  version: number;
  range?: Range;          // the goal containing the position, if any
  fills: Fill[];          // checked fills, cheapest first
  rejected?: { text: string; reason: string }[];
  exhausted?: boolean;    // a budget stopped the search or the rechecks
  steps?: number;         // search steps spent
  error?: string;         // the check stopped before reaching the goal
}

type Fill = {
  text: string;           // the expression
  replacement: string;    // the text replacing the goal, parenthesized as needed
  cost: number;           // Mimer's cost of the expression
  edit: WorkspaceEdit;    // versioned documentChanges for this version
};
```

The server searches at the goal with Agda's Mimer costs (locals,
constructors, record constructors, projections, definitions in scope whose
result has the goal's head, introduction, absurd lambdas) and checks the
whole document again with each proposal in the goal's place, every other
goal an opaque constant. Only proposals that check are `fills`; the others
are `rejected` with the checker's message. Results are cached per document
version and goal, so the request, the commands below, quick fixes and
completion share one search. No fill is not a proof that the goal is
uninhabited. Decision 2291 records the design.

### `ag2o/suggest` and `ag2o/explain` — implemented, opt-in

Params `{ textDocument: { uri }, position }`. Off unless the client passes
`initializationOptions.ag2o.suggest.command`; otherwise both fail with
`-32803` and say how to turn them on. `ag2o/suggest` sends the goal around
the position to the configured provider and answers:

```ts
{
  version: number;
  range: Range;
  fills: { text: string; replacement: string; edit: WorkspaceEdit }[];
  rejected: { text: string; reason: string }[];
  explanation?: { text: string; verified: false; source: string };
}
```

Every entry of `fills` passed the same complete check as `ag2o/fills`;
everything the provider proposed that did not is under `rejected`.
`ag2o/explain` sends the goal and the published diagnostics at the position
and answers `{ version, explanation: { text, verified: false, source } }`.
An explanation is never checked: clients must show it as unverified text and
never apply it. A position with neither a goal nor a diagnostic fails with
`-32602`, as does a suggestion outside every goal.

### `ag2o/hoverInfo` — implemented

Params `{ textDocument: { uri }, position }`. What `textDocument/hover`
shows, as values a hover card renders, or `null` when the position names
nothing:

```ts
{
  version: number;
  range: Range;                 // the name at the position
  name: string;
  kind: string;                 // "data type", "record", "constructor", "field",
                                // "function", "postulate", "bound variable", …
  signature: Display;           // `name : type`, wrapped as the hover wraps it
  qualified?: string;
  module?: string;
  parent?: string;              // the datatype or record of a constructor or field
  constructors?: { name: string; type?: Display }[];  // at most 16
  fields?: { name: string; type?: Display }[];        // at most 16
  builtins?: string[];
  documentation?: string;       // the comment above the declaration, Markdown
  definition?: Location;
  input?: { character: string; key: string }[];       // how to type the name
}
```

### `ag2o/explore` — implemented

With `explore`, the displays of reached goals in `ag2o/goals` and
`ag2o/infoview` (the goal type, each context entry's type and value)
carry `term`, an opaque handle of the printed term, and each span of a
name, variable or goal carries `term`, the handle of the atom it prints.
Handles are valid for the document version of the reply that carried
them; clients must not parse them.

Params `{ term: string, action }`, `action` one of:

| `action` | Result |
| --- | --- |
| `"implicit"` | The term with its hidden and instance arguments shown, `P {Nat} n` |
| `"normalise"` | Its normal form |
| `"unfold"` | A definition's value; fails for a postulate, constructor or stuck name |
| `"type"` | The type of a name, of a variable of the goal's context, or of another goal |

Result `{ display: Display }`, whose `term` and spans carry handles again,
so that exploring nests. A handle of an older version, a closed document,
or a malformed handle fails with `-32602`; an action that does not apply
fails with `-32803` and a message. A handle replays at most 32 steps.
Exploring reuses the editor check of the current goal list, which the
server keeps for the current version only.

## Notifications

### `ag2o/didCheck` — implemented

Server to client, after each `textDocument/publishDiagnostics` for a checked
document version. The server sends it only to a client that declares the
extension in its `initialize` request with `capabilities.experimental.ag2o`
(any value, for example `{}`), so clients that do not know the extension
receive no unknown notifications:

```ts
{ uri: string; version: number; goalCount: number }
```

Clients refresh their goal list and infoview on receipt.

## Commands

`workspace/executeCommand` with `arguments` holding exactly one object:

```ts
{
  uri: string;
  version: number;   // the document version the client saw
  goal: string;      // a goal id of that version
  expression?: string;
  mode?: "simplified" | "normalised" | "instantiated" | "headNormal";
}
```

A `version` that is not the server's latest fails with `-32602`
(`stale document version`). An unknown goal id fails with `-32602`.

Edit-producing commands send `workspace/applyEdit` with a versioned
`documentChanges` edit for that version and answer `{ applied: boolean }`
once the client replies. A client that does not declare
`capabilities.workspace.applyEdit` receives `{ applied: false, edit:
WorkspaceEdit }` instead and may apply the edit itself (an extension). Query commands answer `{ result: Display }`.
Behaviour follows Agda's interaction commands.

| Command | Agda | Kind | Status |
| --- | --- | --- | --- |
| `ag2o.goalTypeAndContext` | `agda2-goal-and-context` | query | implemented |
| `ag2o.inferType` | `agda2-infer-type` | query (needs `expression`, or the goal contents) | implemented |
| `ag2o.normalize` | `agda2-compute-normalised` | query (needs `expression`, or the goal contents) | implemented |
| `ag2o.give` | `agda2-give` | edit | implemented |
| `ag2o.elaborateAndGive` | `agda2-elaborate-give` | edit | implemented |
| `ag2o.refine` | `agda2-refine` | edit | implemented |
| `ag2o.caseSplit` | `agda2-make-case` | edit (`expression`: the variables, or the goal contents) | implemented |
| `ag2o.auto` | `agda2-auto` | edit | implemented |
| `ag2o.solveOne` | `agda2-solve` | edit | implemented |

`expression` defaults to the goal's `contents`. A failed give or refine
answers an error `-32803` with the checker's message and changes nothing.
`mode` is validated but does not change the output yet: the checker reads
every value back in normal form, so all four modes print the normal form.

Each command runs one or more editor checks of the document with the goal
changed, with the same imports, and never edits the document itself:

- `ag2o.goalTypeAndContext` prints Agda's goal buffer: `Goal: T`, a rule of
  60 `—`, and the context innermost first, names aligned below ten
  characters, let-bound entries followed by `x = value`, and
  `(not in scope)` after an inaccessible name.
- `ag2o.inferType` and `ag2o.normalize` check `(let ag2o-term = (e) in ?)` in
  the goal's place and report the type and normal form the checker gave
  `(e)`.
- `ag2o.give` checks the expression in the goal's place and accepts it when
  neither the expression nor the rest of its declaration (up to the next line
  at the first column) has a new error. The expression is parenthesized
  unless it is atomic or fills a whole right-hand side or bracket.
- `ag2o.elaborateAndGive` gives the normal form of the expression.
- `ag2o.refine` with an expression gives `e`, `e ?`, … up to ten new goals,
  the first that is accepted. With an empty goal it introduces, as Agda's
  `introTactic`: `λ x → ?` for a function type (`λ {x} → ?` when hidden), the
  only constructor of a datatype applied to a goal per explicit field,
  `record { f = ? ; … }` for a record type, and otherwise fails with Agda's
  message, such as `Don't know which constructor to introduce of zero suc`.
  With an empty goal of a function type it introduces every leading
  explicit argument at once, as Agda does: `λ x x₁ → ?`.
- `ag2o.auto` gives the cheapest fill of `ag2o/fills`, and fails with
  `-32803` when there is none.
- `ag2o.solveOne` gives a fill only when the search finished within its
  budgets with exactly one checked fill. Agda's solve fills goals whose
  metavariable unification determined; an editor check keeps goals frozen,
  so the unique checked fill stands in for that.
- `ag2o.caseSplit` rewrites the clause whose right-hand side holds the
  goal, found in the document's syntax, including a clause in a `where`
  block, a with-clause, and an operator's clause. It writes one clause per
  combination of the constructors of the named variables, as Agda writes
  them: `f (suc n) = ?`, `g (x ∷ xs) = ?`, `... | suc k = ?`,
  `h {suc n} i = ?`, `u (mk a b) = ?`, `v record { c = c ; d = d } = ?`. A
  field of the variable's own datatype is named after the variable (`f (node
  t x t₁)`), and fresh names avoid the other variables and the names in
  scope (`x₁` when a top-level `x` exists, `fst₁` beside `Σ`'s `fst`). Each
  clause keeps the right-hand side, with every goal in it written `?`, and
  its layout; Agda reprints a multi-line right-hand side on one line. A
  clause the checker rejects is omitted, as Agda omits impossible cases; when
  none is left the first variable becomes `()`. A clause is also omitted
  when `()` checks in place of one of its variables whose type may be empty
  (an indexed or constructorless datatype), as Agda omits a clause with an
  empty telescope (`m fz = ?` for `Fin (suc zero)`, without `m (fs x)`),
  unless every clause would be. A variable bound only by the clause's `...`
  expands it (`w (suc n) | k = ?`); a hidden variable the clause does not
  bind is brought into scope (`h {n} i = ?`) instead of split; a variable of
  an enclosing clause fails with `Cannot split on module parameter n`. With
  no variables it binds the goal type's explicit arguments (`h x x₁ = ?`). A
  `where` block stays after the last clause. At most 64 clauses are written
  and 16 emptiness probes checked.

Every goal also offers its checked fills, at most five, as `quickfix` code
actions titled ``Fill goal with …``, and as `textDocument/completion` items
whose `textEdit` replaces the whole goal. A code action request that the
client sends on its own (`context.triggerKind` 2) only reads cached fills,
so moving the cursor never starts a search.

## Standard features

These standard LSP requests come from the same checks, so clients without
`ag2o/` support (Helix, Zed) get them too. They are advertised as ordinary
server capabilities.

- `textDocument/references`: the declaration and every resolved use of the
  name at the cursor in the open documents (a variable: in its own document),
  honouring `context.includeDeclaration`. At most 4096 locations.
- `textDocument/prepareRename` and `textDocument/rename`: a versioned
  `documentChanges` edit of every occurrence in the open documents. Refused
  (`-32803`) for operators, qualified uses, builtin names, and a declaration
  outside the open documents; a new name with spaces, brackets, `.`, `;`,
  `@`, `"` or `_` is invalid (`-32602`).
- `textDocument/hover`: Markdown when the client accepts it, plain text
  otherwise. An `agda` code block holds the signature in Agda's telescope
  notation (`_++_ : {A : Set} {m n : Nat} → Vec A m → …`), one argument per
  line past 72 characters, with `data` or `record` before a type. A caption
  follows: the kind in bold (`**constructor** of `Nat``), the qualified
  name, the module, `BUILTIN` bindings. A datatype lists its constructors
  and a record its fields with their types (8 shown). After a rule come the
  comment written above the declaration, the input keys of the name's
  characters (`` `ℕ` `\bN` ``), and `Defined at [file:line](uri#Lline)`. A
  client that sets `initializationOptions.ag2o.hover.commandLinks` to `true`
  also gets `[Go to definition](command:ag2o.revealDefinition?[Location])`
  and `[Show in infoview](command:ag2o.showInfoview?[{uri, position}])`,
  with percent-encoded JSON arguments; it must register those commands.
- `workspace/symbol`: the declared names of the open documents containing the
  query, ignoring ASCII case.
- `textDocument/inlayHint`: the type of a binder a reader cannot see,
  after the binder, only within the requested range. Hints are selective:
  - A clause's top-level variable patterns get none: the signature shows
    their types. Nothing inside a type signature, an annotated binder
    (`λ (x : A) →`, `(x : A)`) or a binder followed by its written type
    gets one.
  - Pattern variables inside constructor patterns (`f (suc n)`), in
    with-patterns and in extended lambdas, and unannotated lambda binders,
    get one (category `patternVariables`), and so does a `let` or `where`
    definition without a signature (`letBindings`).
  - A binder group (one lambda's binders, one argument pattern) gets at
    most one hint, a line at most two, and a variable whose name and type
    were already shown in the same top-level declaration none.
  - A label longer than `maxLength` characters (default 30) is cut with `…`
    and carries the full type as its `tooltip`.
  - A binder gets a hint only once the check printed its type at a use.

  The client chooses categories in `initializationOptions` and again with
  `workspace/didChangeConfiguration` settings of the same shape:
  `{ "ag2o": { "inlayHints": { "patternVariables": true, "letBindings":
  true, "implicitArguments": false, "maxLength": 30 } } }`.
  `implicitArguments` is accepted but no implicit-argument hints are
  served yet; when they are, they stay off by default.
- `textDocument/signatureHelp`: the type of the first resolved name of the
  application around the cursor (after the last unclosed bracket or `=` on
  the line), with its explicit argument types as parameters and the
  argument at the cursor active. Triggered by a space.
- `textDocument/codeLens`: above each declaration that starts a line, `◯ n
  goals`, `✗ does not check`, or `✓ checks`, from the published diagnostics
  and the interaction points up to the next such declaration. The lens
  command is empty: it is a label.

## Planned extensions

Each extension is announced by its own member of
`capabilities.experimental.ag2o` once implemented. Where standard LSP has the
feature, the server implements the standard method so clients without
`ag2o/` support (Helix, Zed) get it too.

| Capability member | Feature | Messages |
| --- | --- | --- |
| `profile` | Steps spent per declaration, termination and coverage explanations | `ag2o/profile` |
| (standard) | Inlay hints for implicit and instance arguments | `textDocument/inlayHint` |
| (standard) | Step cost in code lenses | `textDocument/codeLens` |
| (standard) | Completion with types outside goals | `textDocument/completion` |
| (standard) | Call hierarchy | `textDocument/prepareCallHierarchy` |
| (standard) | Case split on a pattern variable | `textDocument/codeAction` (`refactor.rewrite`) |

The shape of each planned message is fixed when it is implemented and
recorded here.
