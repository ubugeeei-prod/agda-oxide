# Architecture

This directory holds the Agda-specific implementation: the `ag2o` entrypoint
and the syntax, semantics, and tooling libraries it shares. What is supported,
refused, and still open is tracked in the [roadmap](roadmap.md).

| Component | Responsibility |
| --- | --- |
| [`bin/`](bin/README.md) | The `ag2o` CLI and all production process I/O |
| [`syntax/`](syntax/README.md) | [Lexing](syntax/lex/README.md), [layout-aware parsing](syntax/parse/README.md), and [lossless dumps](syntax/dump/README.md) |
| [`semantics/`](semantics/README.md) | [Scope](semantics/scope/README.md), [elaboration](semantics/elab/README.md), [core terms and conversion](semantics/core/README.md), [source checking](semantics/check/README.md), [builtin modules](semantics/library/README.md), and [checked HIR dumps](semantics/dump/README.md) |
| [`aot/`](aot/README.md) | Cranelift object and CLIF emission |
| [`semantics/jit/eval/`](semantics/jit/eval/README.md) | EvalJIT experiments for operations inside the type checker |
| [`semantics/jit/runtime/`](semantics/jit/runtime/README.md) | RuntimeJIT for checked user programs and portable execution of supported entries |
| [`fmt/`](fmt/README.md), [`lint/`](lint/README.md) | Formatting and linting over the lossless tokens |
| [`prove/`](prove/README.md) | Bounded proof search for goals |
| [`workspace/`](workspace/README.md), [`lsp/`](lsp/README.md) | Versioned editor documents and the language server |

## EvalJIT and RuntimeJIT

Follow the consumer of the result. A single `ag2o run` invocation first
checks a module, then executes its checked entry. These phases have
different inputs, failure modes and measures of success.

| Question | EvalJIT | RuntimeJIT |
| --- | --- | --- |
| Who calls the code? | The kernel evaluator during checking. | A caller of a checked user program. |
| What can it observe? | A live evaluator operation, an open environment, solved metas and current reduction permissions. | An admitted entry, its representation, arguments and reuse of a prepared handle. |
| What must it preserve? | Reference reductions, blockers, allowed unfolding, fuel, depth and failure. | Program results at the type determined by the input, observable errors and resource limits. |
| What expires? | Site assumptions can change on solving, rollback or a change of visibility. Revalidate before use. | Each handle keeps its original dependencies alive. A new revision can create another handle. |
| Where is it today? | The [installed selector](semantics/core/README.md#evaluator-modes) checks a proposed type ID. A [separate compiler](semantics/jit/eval/README.md) runs in private experiments. | [`run --nat`](semantics/jit/runtime/README.md#compiling-a-natural-function-at-runtime) can compile a unary program with Cranelift. [Scalar selection](semantics/jit/runtime/README.md#running-a-checked-entry) uses stored or interpreted results. |

Keep generally applicable reductions in the [ordinary evaluator](semantics/core/README.md).
Count interpreted plans and prelinked handlers separately from code
generated during a session. [AOT](aot/README.md) can consume the same
program plan and emit an object. The [division of work](../.x/decisions/1390_jit_responsibilities.md)
covers shared mechanisms and the next experiments.

## One source of truth

The front end owns immutable UTF-8 source snapshots. Tokens refer to byte ranges
inside a snapshot rather than allocating a string per token. A lossless green
tree owns position-independent syntax; red views supply parents and absolute
offsets on demand. Formatting, diagnostics, navigation, and elaboration use this
same syntax infrastructure. Byte offsets and editor character positions are
different types and require explicit conversion.

## A continuous lossless-to-semantics infrastructure

The syntax layer retains tokens, comments, layout, delimiters, recovery nodes,
and original spelling. Typed lossless views expose grammatical roles over those
same nodes without copying them into a second, lossy AST. Name resolution,
elaboration, and checking attach query results through snapshot-scoped syntax
identities; semantic state is never mutable payload inside an interned green node.
Identical text in two scopes can resolve differently.

HIR nodes carry origin links back to lossless syntax. Desugaring may map several
lossless nodes to one semantic node, or one lossless node to several semantic nodes.
Represent those mappings explicitly, including synthetic nodes and expansion
origins. An absolute byte offset, a structural hash, or an arena index alone is
not a durable identity across edits. Reuse requires a validated correspondence
between snapshots, owners, and query dependencies.

Formatting reads lossless views; syntax lints do the same. Semantic lints and
the type checker share resolved and checked views and the same query engine.
Tools can operate on incomplete code, but recovery is never permission for the
checker or compiler to accept that code. Diagnostics and fixes retain exact source
origins and are invalidated when those origins change. A malformed byte is still
retained, even if no semantic view can be constructed for it.

Trivia is observable by formatting and diagnostics. In Agda, whitespace can also
change layout and therefore semantics. Semantic invalidation must depend on the
validated layout-aware lossless result rather than simply ignoring all trivia.

The semantic representation is HIR: scoped dependent terms, declaration identities,
metavariables, universe constraints, and erasure information. Bidirectional
elaboration and a small type checker are distinct trust boundaries. Reduction
uses shared closures and environments; conversion checks reduce only as needed.
Metavariable solutions, transparency, reduction policy, and universe constraints
are dependencies of checking queries, not hidden mutable global state.

The ahead-of-time compilation path is:

```
source snapshot -> lossless green tree / red views -> checked HIR
                                                       |
                                            Cranelift build API
                                                       |
                                                 native object
```

Cranelift IR is constructed in memory through Rust APIs. No generated Haskell,
external compiler process, textual IR round trip, or separate serialized
intermediate language belongs in this path. Runtime representation and erasure
must be decided explicitly when lowering checked HIR. Cranelift alone does not
provide an Agda runtime, garbage collector, or dependent type checker.

Human-readable dumps support debugging and snapshot review. Ag2O renders the
lossless tree and checked HIR with its own notation. The native backend uses
Cranelift's official CLIF writer for verified functions. Dump text can change
with the IR and its renderer. Compiler passes and tool integrations use typed,
in-memory APIs. [Snapshot review](../lib/snap/README.md) · [CLI usage](bin/README.md)

## Ownership and allocation

OxCaml modules depend only on the compiler's bundled standard library and runtime.
Do not add third-party OCaml/opam packages, including convenience containers,
serialization libraries, concurrency frameworks, or performance shims. Implement
needed primitives locally with colocated specifications and tests. Bundled
standard-library modules such as Unix are permitted for developer orchestration.
The Rust Cranelift dependency graph is an explicit, separate backend boundary.
Developer tools such as Git, Dune, Agda, and manifest/notice utilities are not
dependencies of a distributed Ag2O compiler executable.

Start with compact token arrays, immutable snapshots, arena-local identities,
append-only semantic arenas, and bounded caches. Do not intern entire files in a
process-global table. Hashes accelerate lookup; equality confirms cache identity.
Retain a source snapshot for as long as any token slice refers to it.

The Rust bridge exposes a versioned C ABI with explicit lengths, fixed-width
fields, status codes, and paired allocation/release operations. One foreign call
compiles a whole command buffer; never cross the FFI boundary once per token or
IR instruction. Rust panics must not unwind through OxCaml. GC-managed pointers must not escape a
call without a documented rooting or copying strategy. Backend-owned native
buffers must not alias mutable OCaml storage. Backend verification stays enabled
in validation builds.

## Incrementality and concurrency

Distinguish red/green syntax trees from red/green query validation. Queries track
their actual inputs. A changed revision is not necessarily a changed result.
Revalidate dependencies, compare results, and propagate semantic changes only.
Cache keys include compiler version, target, flags, imported interfaces, and all
checker policies that influence results. Never persist an incomplete proof as a
checked result. Cycles, cancellation, failed queries, and concurrent requests need
explicit states and tests.

Read-only snapshots can be shared between domains. Mutable arenas and elaboration
state belong to one owner until published. `ag2o check` checks the files of one
request on several domains and shares checked import closures between them; see
[parallel map](../lib/parallel/README.md) and decision 0216. Each worker keeps
its own elaboration state, and results are reported in input order. Further
parallelism follows independent dependency components, after deterministic
sequential behavior. A canceled edit must never publish results into a newer
revision.

## Performance evidence

Measure cold and warm builds, no-op and single-declaration edits, allocation,
peak resident memory, retained cache bytes, and wall time separately. Preserve raw
samples, environment, upstream revisions, and rejected runs. Benchmark against
pinned upstream Agda with the same work and correctness outcome. Do not disable
termination, positivity, coverage, or universe checks to win a benchmark.

Scalar scanners are the portable baseline. Add SWAR and SIMD only behind exact
equivalence tests, architecture dispatch, and measured wins on representative
Unicode-heavy sources. OxCaml's current ARM SIMD limitations must not become
assumptions about the Agda language. Source reading and diagnostics must account
for short reads, exceptions, malformed UTF-8, CRLF, and EOF without a final newline.

## Proof boundary

Each implementation module has a colocated specification, laws, tests, and a
written correspondence statement. Safe Agda proofs must not use postulates,
holes, unsafe pragmas, or disabled termination/positivity checks. A proof about a
model is not a proof that hand-written OxCaml refines that model. Executable
cross-language comparisons provide additional evidence, not a replacement for
refinement. Foreign code, the compiler, OS I/O, and hardware remain explicit trust
boundaries until covered by an appropriate argument.

Phase 2 checks the repository's Agda specifications using Ag2O and independently
compares results with pinned upstream Agda. Circular self-acceptance is not evidence
of soundness.
