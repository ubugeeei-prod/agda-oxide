# EvalJIT and RuntimeJIT

Choose the library by who consumes its result. During checking,
[EvalJIT](eval/README.md) can specialize an operation of the evaluator.
After the checker accepts a module, [RuntimeJIT](runtime/README.md)
can execute a supported user entry. A single `ag2o run` invocation goes
through both phases of the language implementation. Each phase has
its own execution conditions and fallback.

```text
source → check and elaborate → checked module → select entry
             │                                      │
             ├─ ordinary evaluator                  ├─ scalar or Boolean residual
             ├─ installed type selector             └─ erased unary plan
             └─ experimental EvalJIT                     ├─ portable evaluation
                (private driver)                         ├─ prepared batch
                                                         └─ AOT object or CLIF dump
```

The [installed evaluator](../semantics/core/README.md#evaluator-modes)
defaults to `reference`. Its `native` mode can generate a selector for
Boolean type families. That mode does not load the experimental compiler.
The separate `run --nat` path executes a prepared unary plan in OxCaml.
[AOT](../aot/README.md) consumes the same plan for an object or CLIF dump.
Only that direction crosses the package boundary.

## Link the libraries you use

The [Dune project](dune-project) owns four public libraries in the
`agx-jit` package. The names below are Dune dependencies. Use the
module in the second column in OxCaml source.

| Public library | Module | Caller |
| --- | --- | --- |
| `agx-jit.eval` | [`Eval_jit`](eval/eval_jit.mli) | A checker experiment preparing, interpreting or emitting a guarded reduction |
| `agx-jit.runtime` | [`Runtime_jit`](runtime/runtime_jit.mli) | A checked scalar entry, Boolean residual or nonempty vector projection |
| `agx-jit.runtime.natural` | [`Nat_jit`](runtime/nat_jit.mli) | A consumer of unary plans, prepared handles and batches |
| `agx-jit.runtime.erased` | [`Nat_erased`](runtime/nat_erased.mli) | The front end from checked entries through erased IR to unary plans |

For example, link both unary libraries when calling
`Nat_jit.prepare ~front_end:Nat_erased.front_end`. All four libraries build
independently of the Rust bridge. The combined CLI links the AOT package
for its build and dump commands. The
[semantics libraries](../semantics/README.md) provide terms, evaluator
operations and checked snapshots. They have no dependency on this
package. The [migration record](../../.x/decisions/1394_jit_package.md)
maps earlier public names to these entry points.

## Follow a call

| Decision | [EvalJIT](eval/README.md#execution-path) | [RuntimeJIT](runtime/README.md#execution-paths) |
| --- | --- | --- |
| What authorizes execution? | A valid site in the current checker and guards on live operands | A checked snapshot, an admitted entry and validated input representation |
| What can be reused? | A bounded plan and code for matching instruction schedules | A residual or prepared handle for one checked computation |
| What changes on an edit? | Discard stale observations and recheck solution identity, scope and reduction permissions | Prepare a new handle for changed code. Existing handles keep their own computation. |
| How does fallback work? | Resume the reference operation at the first unfinished step | Use the plan evaluator for a portable request. Preserve admission and execution errors. |
| What must agree? | Reduction result, blockers, depth, fuel and failures | Tagged result, representation, overflow and resource outcomes |

Keep reductions that work unconditionally in the ordinary evaluator.
A guard on one invocation establishes a local fact. It cannot change
definitional equality or authorize erasure in the checker. Adopting
generated reductions directly places that code and its loader in the
logical trusted computing base. Runtime code belongs to the execution
trusted computing base. Its successful execution provides no proof
of conversion.

## Check the cost and the contract

Run `dune build @agda-oxide/jit/runtest` for both suites and
`./x check` for the workspace checks, including the colocated Agda
models. The models establish specific properties under their stated
assumptions. Differential tests compare executable paths.

Price generation against the cheapest active alternative. Count the
work of recording, guards, misses, compilation and loading. Charge
each shared schedule once. The [EvalJIT measurements](../../.x/bench/history/2026_12_15_eval_jit_edges/README.md)
use an equal checker step budget. The [RuntimeJIT measurements](../../.x/bench/history/2026_12_15_runtime_jit_calls/README.md)
start with a checked snapshot and vary the branch mix and handle reuse.
Each consumer needs its own promotion policy. See the
[architecture decision](../../.x/decisions/1390_jit_responsibilities.md)
and [roadmap](../roadmap.md#native-compilation).
