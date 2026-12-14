# Cross the JavaScript boundary with data first and trusted bindings second

[Decision 1341](1341_compile_agda_to_javascript_and_wasm.md) compiles
checked Agda to ES modules. The documentation site and the playground UI,
which the owner wants written in Agda, must reach the DOM, Monaco and the
checker worker. This record decides how Agda code crosses into JavaScript,
and sketches the bindings, native addons, HMR and the test runner built on
it.

## Two mechanisms

### Effects as data (safe)

An Agda program describes what it wants done as a value of an ordinary
datatype: a virtual DOM tree with event handlers that produce messages, a
list of commands (`post-message`, `set-timeout`, `fetch`), subscriptions.
A JavaScript host at the root interprets those values and feeds results back
as messages to a pure `update` function, as in the Elm architecture.

- The Agda side stays `--safe`: every library under
  [`lib/agda`](../../lib/agda/README.md) keeps its flags, its proofs still
  apply to the code that runs, and nothing in Agda is trusted.
- The contract is the datatype. The `.d.ts` emitter describes its compiled
  shape (`{ tag, f0, … }` and records by field name), so the TypeScript host
  is type-checked against it.
- Effects stay at the root, as `agda-oxide/bin/agx.ml` owns them for the
  checker. The host is the only code that touches the DOM.

This is the first mechanism the UI libraries use. The milestone page in
[`apps/website/agda_demo`](../../apps/website/agda_demo/README.md) renders a
`--safe` counter through a 60-line host.

### Foreign postulates (trusted)

```agda
postulate
  Node : Set
  create-element : String → JS Node
{-# COMPILE JS Node = undefined #-}
{-# COMPILE JS create-element = s => () => document.createElement(s) #-}
```

- Only a postulate may carry `{-# COMPILE JS name = code #-}`. A binding on a
  function, constructor or datatype is refused: it would replace code the
  checker verified. `{-# FOREIGN JS … #-}` blocks are copied verbatim after
  the runtime and may hold `import` declarations.
- `--safe` already rejects `postulate` and `COMPILE`, and a `--safe` module
  cannot import a module that is not safe. A program that uses a binding is
  therefore visibly outside `--safe`, and the emitted module lists every
  binding it uses in its header. The backend never relaxes either check.
- The code receives every argument curried, including types and levels as
  the erased sentinel, which is the convention of Agda's own JavaScript
  backend, so existing `COMPILE JS` bindings keep working.
- Data crosses in the compiled representation of decision 1341: naturals
  as a `number` up to 2⁵³ − 1 and a `bigint` above
  ([decision 1397](1397_javascript_small_naturals.md)), `string`, `boolean`,
  `number`, cons cells and `{ tag, … }` objects. A binding that returns a
  natural returns it in that normal form; one that receives a number from
  JavaScript checks it first. A binding that throws is a host failure, never
  an Agda value.
- Foreign libraries form their own group, `lib/agda/ffi_*`, which holds only
  opaque types, postulates and their bindings, with no proofs. Their
  `.agda-lib` omits `--safe` and says so in its README; Ag2O and Agda still
  check every module. The rest of `lib/agda` stays `--safe` as
  [decision 1328](1328_agda_libraries.md#foreign-libraries-amended) requires,
  and `verify` rejects a safe library that depends on a foreign one. The
  first is [`ag2o-ffi_js`](../../lib/agda/ffi_js/README.md): `JS A` actions
  and the console, with a program the backend's tests run under Node.

`JS A` is an effect: a JavaScript thunk `() => a`. `pure`, `_>>=_` and
`run` at the root are the only ways to sequence it. Asynchronous operations
take a callback (`then : Promise A → (A → JS ⊤) → JS ⊤`), so nothing blocks.
JavaScript objects are opaque postulated types: Agda can pass them on but
cannot inspect or compare them unless a binding offers that.

## WebIDL bindings

[`ag2o-webidl`](../../lib/agda/webidl/README.md) holds the generator, a safe
Agda program that this backend compiles and Node runs, and
[`ffi_js.dom`](../../lib/agda/ffi_js/ffi_js/dom.agda) is its output for the DOM
subset the UI libraries use, written as
[WebIDL](../../lib/agda/ffi_js/ffi_js/dom.webidl). The first slice covers the
interface, attribute, operation, nullable, `unsigned long` and
`EventListener` rows below; dictionaries, enums, sequences, promises,
overloads and variadic members come with their first user. Compiling the
generator exposed a strictness cost: `if_then_else_` written as a function
evaluated both branches, which made the recursive lexer exponential, so the
erased IR now turns a saturated call of a Boolean selector into a lazy
conditional (`If`).

| WebIDL | Agda | Glue |
| --- | --- | --- |
| `interface X : Y` | `postulate X : Set`, `X→Y : X → Y` | identity upcast |
| attribute | `get-a : X → JS T`, `set-a : X → T → JS ⊤` | property access |
| operation | `op : X → A → JS R`; overloads numbered | method call |
| `DOMString`, `USVString` | `String` | none |
| `boolean` | `Bool` | none |
| `long`, `unsigned long`, `double` | `Int`, `Nat`, `Float` | range check, `Number` |
| `T?` | `Maybe T` | `null` ↔ `nothing` |
| `sequence<T>` | `List T` | array ↔ cons cells |
| `dictionary` | record | object literal |
| `enum` | datatype | string ↔ tag |
| `callback` | Agda function into `JS` | curried call |
| `Promise<T>` | `Promise T` with `then` | — |

The generated modules are foreign libraries. They are deterministic in the
input files, so regenerated bindings are reviewed as diffs. The parser is a
total Agda function over the WebIDL grammar, so its own properties
(round-tripping names, rejecting unsupported constructs) are proved in the
safe part.

## Other foreign interfaces (notes)

- **OCaml and OxCaml.** The same IR can print OCaml: constructors as variants,
  records as records, naturals as `Natural` from `lib/natural`. `COMPILE
  OCaml` bindings would follow the JavaScript rules. OxCaml modes give a
  checked meaning to locality: an Agda function that only reads its argument
  could be exported `@ local`. This needs a separate backend and record.
- **Haskell.** Agda's MAlonzo backend already targets GHC; Ag2O can accept
  `COMPILE GHC` bindings with the same trust rules, but emitting Haskell is
  out of scope until a client needs it.
- **agda-napi.** A Node native addon from Agda, analogous to napi-rs: the
  Cranelift AOT compiles the module, and a generated C shim registers each
  export with N-API, converting arguments by the same table and the
  `.d.ts` that this backend already writes. JavaScript values are held as
  `napi_ref` handles released when their Agda owner is done; a pure export
  can run as `napi_async_work` on a worker thread and resolve a `Promise`,
  since it has no effects to race. It needs the AOT to compile closures and
  heap data first, which it does not yet do.

## The UI compilation pipeline (design)

The owner's design for the UI framework (signals after Solid, compilation
after Vue Vapor, server components and Composed Async) places these IRs
above the erased IR, in this order:

```
Agda + html⟦ ⟧  → lossless CST → scope and elaboration (checked arena)
  → Typed UI IR → server/client partition
      → server IR → native or Wasm, streaming HTML
      → client IR → reactive graph IR → Wasm logic + generated DOM JavaScript
```

- **Erased IR first.** Every executable part of a component, its handlers,
  computed functions and server code, is ordinary checked Agda and is lowered
  by `Erase` like any other definition. The UI IRs refer to those
  definitions by id; they never contain a second expression language.
- **Typed UI IR.** Built from a checked component, before erasure, so it
  still knows each signal's type, availability (`ready` or `mayWait`) and
  environment (`server` or `client`). Its operations are `Template` (the
  static DOM of a block), `BindText`, `BindAttribute`, `Event`, `Branch`,
  `For` (keyed), `Suspense`, `ServerComponent`, `ClientComponent` and
  `ServerFunction`. Lane B owns the Agda types it is read from (`ui.view`,
  `signals.graph`, the `html⟦ ⟧` surface); this lane owns reading the checked
  values into the IR and everything after it. Until the surface syntax
  exists, the IR is read from checked `View` values, which already have this
  shape.
- **Partition.** A definition reachable only from `Server` code is never
  emitted into a client artifact; the partition works on the erased IR's call
  graph, so a client bundle can be checked to contain no server definition.
  `expose`d server functions get generated RPC stubs; their argument and
  result types must have a serializable representation, which the compiler
  checks from the checked types, and the server stub validates its input.
- **Reactive graph IR.** `Source`, `Computed`, `Async`, `Optimistic` and
  `Binding` nodes. Dependencies known from the checked graph (in `ag2o-signals`
  a node names only earlier nodes) are wired at compile time; only
  `Branch`/`For` regions and `Async` generations are tracked at run time.
- **Responsibilities.** The signal graph and state run in Wasm first, to be
  measured against a JavaScript graph; DOM operations, event delegation and
  hydration are generated JavaScript; asynchronous IO belongs to the host;
  Suspense scheduling holds a boundary's DOM writes until one generation is
  complete, so mixed states never show.
- **Streaming SSR.** A server `Suspense` boundary is a flush point: the shell
  and fallbacks stream first, then each boundary's HTML and client references
  as its data resolves.

The first milestones run this pipeline by interpretation: the checked view
is executed by the erased IR's JavaScript, and a small host applies the
resulting DOM patches. The
[signal counter](../../apps/website/agda_demo/signal_counter.agda) does this
with `ag2o-ui` today: Agda returns the patch of each batch's sweep and the host
updates one text node per click. Each later step replaces interpretation with
generated code, one IR at a time, and is measured.

## HMR and the test runner (sketches)

- **HMR.** Emit one ES module per Agda module with stable export names,
  importing its dependencies' modules. A Vite plugin keeps one Ag2O session
  open, rechecks a changed module and its dependents through the existing
  incremental checker, re-emits only modules whose output changed, and
  accepts the update with `import.meta.hot`. An Elm-architecture model
  survives a reload when the checker reports its type unchanged.
- **Tests and Browser Mode.** Propositional tests (`refl`) need no runtime.
  Runtime tests are top-level values of a `Test` datatype in `lib/agda`;
  `ag2o test --target js` compiles them, runs them in Node workers, or serves
  them to a browser for tests that use DOM bindings, and reports one line per
  test. Each test module is self-contained, so runs parallelize by module.

## Open questions

- Whether foreign libraries need their own decision for the verify rules,
  which currently check `lib/agda` with `--safe`.
- How generated WebIDL bindings name overloads stably across specification
  updates.
