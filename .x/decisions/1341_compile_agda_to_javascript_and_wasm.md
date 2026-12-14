# Compile checked Agda programs to JavaScript and WebAssembly

The [JIT and AOT](../../agda-oxide/aot/README.md) run a scalar fragment:
naturals, Booleans and small records. The libraries planned under `lib/agda/`
(signals, a declarative UI, a router, Markdown and the site generator) and the
owner's goal of writing the playground and the documentation site in Agda need
ordinary programs: data types, records, closures, strings and lists, running in
a browser. This record chooses how `ag2o` compiles such programs.

## Priorities

The docs site and the playground UI are the first clients. They need, in order:

1. ES modules that Vite can import, with deterministic bytes so the website
   build is reproducible.
2. `String`, `Char`, `List`, records, data types and closures.
3. A JavaScript FFI good enough for the DOM, Monaco and `postMessage` to the
   existing checker worker, with DOM bindings generated from WebIDL.

Wasm, the native-addon bridge and HMR follow once these work.

## Pipeline

```
checked arena (Check.t)
  ── select reachable definitions from the root module's exports
  ── erase: drop types, levels, erased (@0) and irrelevant arguments
  ── lower case trees to an untyped IR (Erase)
  ── emit (a) an ES module and a .d.ts, or (b) a Wasm GC module (later)
```

The input is the checker's arena after a successful check, never source
syntax. Only definitions the checker accepted are compiled. A module with an
unsolved goal or a failed declaration never reaches the backend, because
`Check.run` returns an error for it.

### Erasure

An argument or a constructor field is erased when the checker's types say it
cannot be observed at run time:

- its binder is marked `@0`/`@erased` or irrelevant (`.x`);
- its domain is a sort (`Set ℓ`, `Prop ℓ`, `SSet`, `Setω`) or a function type
  ending in a sort, so the argument is a type or a type family;
- its domain is `Level`.

Erasure is decided per global from its checked type telescope, so the
definition and every saturated call to it agree. A function takes as many
arguments as the longest path of its case tree binds or its type telescope
shows, whichever is more; a path that binds fewer applies its body to the
rest. An alias such as `_++_ = primStringAppend` therefore becomes a
two-argument function rather than a constant holding a closure. Expanding
can repeat work a constant closure would have shared, which no checked
program can observe. An argument that the type
telescope does not decide syntactically (for example a binder introduced by a
type that only reduces to a function type) is kept. Keeping an argument is
always correct: erasure only removes work.

Erased positions compile to one runtime sentinel. A type former, a postulated
type, `Pi`, `Sort` and a variable bound by an erased binder all compile to it.
Unknown callees (local closures) receive every argument, including the
sentinel for types, so a lambda never needs its type. Only known globals use
the shorter calling convention. A global used unsaturated becomes a curried
closure over its full Agda arity that ignores the erased positions.

A split on an erased scrutinee is admitted only when one branch is possible,
such as `refl`. Its fields are bound to the sentinel. Anything else is refused
at compile time.

### One erased IR for every backend

[`Erase`](../../agda-oxide/erase/erase.mli) defines the IR and the lowering
into it. It belongs to no backend: the JavaScript emitter consumes it now,
and the Wasm emitter and the native compiler
([decision 1338](1338_native_inductive_data.md)) are to consume the same
type instead of lowering checked HIR a second time. It guarantees what that
record asks for:

- **Erasure is explicit.** Types, levels, `@0` and irrelevant arguments and
  proof-like values (below) are removed from definitions, calls and
  constructor fields. The sentinel `Erased` remains only as an argument of a
  closure call, where an unknown function receives every argument, and as
  the value of a call to a type former or a proof.
- **Case trees stay case trees.** A `Switch` names its datatype, scrutinizes
  one local and has one arm per present constructor with its ordinal and
  its retained fields bound in order; a missing constructor is an explicit
  `Unreachable` default, and an absurd leaf is `Unreachable`. Literal
  patterns are a separate `Literal_switch`.
- **Builtins stay recognizable.** Builtin naturals are their own shapes
  (`Natural_zero`, `Natural_suc`) and switch kind, and `_+_`, `_-_`, `_*_`,
  `_==_`, `_<_` and the division helpers are `Primitive` operations. Strings,
  characters, floats and words have their primitives too.
- **Constructors carry their datatype and ordinal.** A record constructor
  carries its datatype and its retained field names, so a backend may
  flatten it, and a projection `Field (record, index, name)` carries the
  field's position among the retained fields as well as its name.
- **Known calls are first-order.** `Call (f, args)` passes exactly the
  retained parameters of a definition; a constant is `Constant f`.
  Closures are the explicit forms `Lambda` and `Apply`. `Erase.lift` turns
  each `Lambda` into a new definition whose parameters are the captured
  locals followed by its own, leaving a `Closure` of that definition and
  its captured values; a lambda applied on the spot becomes a direct `Call`.
  Native code consumes the lifted program, and so does the CLI. Written out
  one definition per lambda, lifted JavaScript was 3.5 times the size of the
  unlifted module for `ag2o-ui` (282 KB against 79 KB): nearly every lifted
  definition is a small lambda that one closure or one immediate call uses,
  and each became a named function plus a forwarding arrow. The emitter now
  writes such a definition back in place as an arrow function, which is
  sound because lifting keeps local numbers, and the lifted module is 79 KB.
  The conformance runs execute the unlifted module and the lifted one with
  every definition kept, and require the same results.
- **Evaluation order is fixed.** Arguments are evaluated left to right
  before a call, `Let` before its body. Expressions have no effects other
  than resource exhaustion, so the order matters only for which failure is
  reported.
- **Self tail calls are marked.** `Again args` restarts the enclosing
  definition, so each backend can emit a loop.

The IR does not carry types; the declaration emitter reads them from the
checked arena.

### Proof-like values

A datatype or record with at most one constructor whose fields are all
erasable, such as `_≡_`, `⊤`, `⊥` or `Acc`, carries no information, nor does
a function type into one, such as `¬ A`. Arguments and fields of such types
are erased, a function whose result has such a type is not compiled, and a
split on such a value takes its only branch (or is unreachable). Without
this rule the strict backend computed the equality proofs inside `yes`
values, which the checker's call-by-need evaluator never forces, and one
playground example ran for minutes.


### Erasure rules, in full

The rules match Agda's `--erasure` and MAlonzo's treat-as-erased analysis
where those apply, and add one whole-program rule:

1. A binder marked `@0`/`@erased` or irrelevant, and a domain that is a sort
   (`Set ℓ`, `Prop ℓ`, `Setω`, `SSet`) or `Level`, after reading a solved
   metavariable to its solution. Without that reading, a generalized
   variable's type (`variable A : Set`) stayed a metavariable, so `length`
   took its element type at run time and rebuilt the solution's closures on
   every recursive call.
2. A value of a datatype whose type ends in `Prop`: it is definitionally
   irrelevant.
3. A value of a proof-like type: a datatype or record with at most one
   constructor whose fields are all erasable, or a function into one, such
   as `_≡_`, `⊤`, `⊥`, `Acc` or `¬ A`.
4. A value of a datatype that the whole program never inspects. Lowering
   starts with every datatype erased except those an export's type names,
   records the datatypes the code still splits on, matches, projects or
   passes to a primitive that reads data (such as `primStringFromList`), keeps
   those, and repeats until nothing changes. The final program inspects no
   erased datatype, so no result can depend on an erased value. Bounds such
   as `_≤_` and `All`/`Any` witnesses that only proofs inspect vanish with
   those proofs; a `Dec` that code matches on stays. A program with foreign
   bindings skips this rule, because foreign code may inspect anything, and
   so does a program with an export whose type is not fully known, such as a
   UI component behind a type alias, whose values a JavaScript runtime reads.

On the Markdown renderer (`markdown.batch`) the rules together cut retired
instructions by 33% on the CommonMark examples and by 50–61% on 7 KB pages,
with identical output.

### Runtime representation (JavaScript)

| Agda | JavaScript |
| --- | --- |
| `Nat` (builtin) | a `number` up to 2⁵³ − 1, else a `bigint` ([decision 1397](1397_javascript_small_naturals.md)); `zero`/`suc` are `0`/`$suc(x)`, a split tests `x === 0` |
| `Bool` (builtin) | `boolean` |
| `String` | `string` |
| `Char` | a `string` of one code point |
| `Float` | `number` |
| `Word64` | `bigint` reduced modulo 2⁶⁴ |
| other data | a frozen-shape object `{ tag, f0, …, fn }` with the constructor's ordinal; nullary constructors are shared constants |
| record | an object with the record's field names, in declaration order |
| function | a JS function over its retained parameters; closures are curried unary functions |
| erased value | the sentinel `undefined` |

Characters are strings rather than code-point numbers because the UI code
mostly concatenates and compares them; `primCharToNat` reads the code point.
`primNatToChar` maps surrogates and values beyond U+10FFFF to U+FFFD, as Agda
does.

### Evaluation order

Agda is total, so the result does not depend on evaluation order: any
strategy that terminates computes the evaluator's normal form. The backend is
strict (call by value) for inductive data, which matches JavaScript and is
fastest for the UI code. Two places need laziness to keep termination:

- a definition with no retained arguments (a CAF) is evaluated once on first
  use, so module initialization never runs a constant before the constants it
  depends on (an exported constant is still computed when the module is
  imported);
- a record defined by copatterns without eta (a coinductive record such as a
  stream) is an object whose fields are memoized getters.

Strict evaluation can do more work than the checker's call-by-need evaluator
when an argument is discarded, for example `if_then_else_` written as a
function. That is a cost, never a different result. `If` also records where
the selector took its condition and branches, so native code, which evaluates
all three like a strict call, reports the same first failure
([decision 1354](1354_native_erased_front_end.md)). Self tail calls become
loops, because JavaScript engines do not eliminate tail calls; other deep
recursion can still exhaust the JavaScript stack, which is a resource failure,
distinct from a semantic error.

### ES module format

`ag2o build --target js -o OUT.mjs FILE` writes one self-contained ES module
for the root module and every definition it reaches, and `OUT.d.mts` beside
it (`OUT.d.ts` for a `.js` output), through the CLI root's file-writing
operation. `--export NAME` selects the roots; by default every top-level
definition except the elaborator's `with` functions is exported.
The runtime prelude is inlined, so the output needs no package. Exports are the
root module's top-level definitions under injectively mangled names: ASCII
letters, digits and `_` are kept and every other code point becomes `$hex$`.
Reserved words get a trailing `$`. Internal definitions use the mangled
qualified name, so output depends only on the source, not on arena numbering
or hash order. Bytes are deterministic, which the website build needs. A later
slice emits one module per Agda module for HMR (see the FFI record).

### `.d.ts`

The declaration file maps the type telescope: erased type arguments become
generic parameters, builtin types map as in the table, a compiled data type
becomes a discriminated union of its constructors, a record an object type,
and a function a TypeScript function over its retained parameters. A type the
emitter cannot express becomes `unknown`, which is sound for a consumer.

### WebAssembly

Cranelift does not emit WebAssembly, so [`Wasm_emit`](../../agda-oxide/wasm/README.md)
emits WebAssembly GC directly from the lifted IR, with its own binary
encoder. The first slice, implemented, makes every value an `anyref`:
naturals are structs of `i64` that trap when they leave its range (resource
exhaustion, not a result), Booleans `i31ref`, constructors and records one
struct type with datatype, tag and a field array, closures a struct of a
table slot and captured values applied through `call_indirect` and
trampolines, and erased values `null`. Constants are cached in globals and
self tail calls are loops. Every conformance module also runs as Wasm under
Node with the same comparison against the evaluator. Strings, characters,
floats and words followed in [decision 1365](1365_wasm_strings.md):
JavaScript strings through the `wasm:js-string` builtins in the browser,
owned UTF-16 arrays for WASI. All 122 modules now compile in both modes and
175 values agree. Naturals are now `i31ref` below 2³⁰ − 2, `i64` structs
below 2⁶³ and limb arrays above, with no trap
([decision 1365](1365_wasm_strings.md#naturals-amended)). Next:
`return_call` for mutual tail calls, and measuring the signal graph in Wasm
against JavaScript, as the UI design asks.

## Trust and soundness

- Compiled code relies only on what the checker verified, plus the trusted
  bindings listed below. The backend refuses a postulate, an unimplemented
  primitive or a definition with withheld clauses that it cannot compile; it
  never substitutes a stub.
- `Copattern`, `Unreachable` and erased splits are compiled to code that the
  checker proved unreachable or total. An `Unreachable` leaf throws, which can
  only happen if a trusted binding lied.
- Foreign bindings come only from `{-# COMPILE JS name = code #-}` pragmas on
  postulates. `--safe` already rejects `COMPILE` and `postulate`, so a
  `--safe` module cannot depend on foreign code, and the backend does not
  relax that check. Every binding used by an output is listed in the output's
  header as trusted.
- Abstract definitions are compiled from their real clauses. Abstraction
  restricts conversion, not execution.

## Evidence

The [erasure model](../../agda-oxide/erase/erase.agda) shows that a body that
reads only retained positions computes the same value after its reads are
renumbered into the retained arguments, that the emitted split selects the
clause pattern matching selects, and that the self-call loop computes the
recursive definition. The [object model](../../agda-oxide/js/js_emit.agda)
shows that a constructor object read back with the constructor's arity gives
the constructor and its fields. Both check with pinned Agda 2.8.0 and with
Ag2O in all four evaluation modes; they are specification proofs about
models, not a refinement proof of the OCaml code.

The [end-to-end test](../../agda-oxide/js/js_emit_test.ml) is the
executable conformance check. For every playground example and owned
fixture it lowers each top-level definition, runs the emitted module under
Node, and compares every closed first-order value with the checker's
evaluator: the evaluator's normal form is read back and lowered to a
JavaScript literal beside the compiled definition, and the two are compared
structurally. `verify javascript-rules` generates one Dune rule per module
from the inventory, as for the fixture dumps, so only a changed module or a
changed backend reruns. Each module has its own
[snapshot](../fixtures/.snap/javascript) of the agreeing values and every
refused root with its reason; any disagreement fails its rule. Each run is
bounded: Node gets 60 seconds, each evaluator normal form 5 M kernel steps,
and each lowering 4 M IR nodes, so the 127 runs cannot exceed about two hours
in the worst case and took 9 seconds in parallel locally.

[Measurements](../bench/history/2026_12_14_javascript_backend/README.md)
put the compiled JavaScript about nine times behind the AOT executable and
about ten times ahead of the evaluator on a structural recursion over
naturals.

## Open questions

- Cubical primitives, higher inductive types, reflection and `primShowFloat`
  are refused.
- Character predicates, simple case mappings and `primShowChar`/`primShowString`
  use the checker's Unicode 15.1 tables from `lib/text/unicode`, emitted as
  sorted ranges and pairs into a module that uses them (about 51 KB, 20 KB
  compressed). The engine's own tables gave different answers, for example
  `toLowerCase` of `İ` is two code points where the simple mapping is `i`.
  Emitting only the tables a module uses would shrink the cost.
- Per-module output and incremental rebuilds for HMR.
- Representing `Int` and `Nat` with small JavaScript numbers when a range
  analysis proves them bounded.
- Instance arguments and `with` helpers are compiled as ordinary globals;
  reflection (`TC`) is refused.
