# Keep the object backend outside both JITs

A unary run previously emitted a function through the same bridge as
`build object --nat`. That made a consumer of the runtime, including its
erased front end, link a host object compiler. EvalJIT already had no such
dependency. Keep the plan as the boundary.

- `Nat_jit.prepare` obtains one plan from the checked input. A run owns
  registers, a fresh logical arena per input and 4,096 shared reentries.
  No executable pages belong to its handle. Keep `?native` and the byte
  count query compatible with callers that support portable execution.
- `agx-aot.lower_unary` takes the same front end. Move `object_file`,
  `object_code` and `dump` to `Lower_unary`. Keeping these methods on
  `Nat_jit` would require a reverse dependency or a process-wide backend
  hook. The object emitter always guards the input word. The combined
  CLI links it explicitly.
- Keep wide-loop, alias and checked-product cases in both suites via
  source-only test inputs. Compare the lowered additions directly when
  testing predecessor reuse. A machine-code size test could pass vacuously
  when neither handle has a mapping.

Recursive Dune rules for the EvalJIT archive and the scalar, erased and
unary runtime tests contain no AOT or Cranelift dependencies. The CLI
tests exercise the shared entry points. The Agda models cover the
artifact budget and failure masks. Machine-code correctness remains a
separate obligation.

[Measurements](../bench/history/2026_12_28_unary_execution/README.md)
show that dispatching every step of a long loop is costly.
Which repetitions can be summarized while retaining the exact first
failure and the budget seen by the continuation?
