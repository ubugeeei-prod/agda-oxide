# EvalJIT for solved applications

This compiler specializes an operation of the type checker. It consumes
a solution observed by the current evaluator and emits an OxCaml
expression over the current open environment. The ordinary checker has
no dependency on this library. The [Woset driver](../../../../.x/bench/history/2026_12_14_eval_jit_rules/README.md)
owns profiling, batching, native loading and the trust choice. It uses
a private process and publishes no user program.

## From an observation to a call

1. Create one `Eval_jit.Rules.cubical st` per compilation batch. This
   binds the current PathP and transport IDs. Other heads may opt into
   an existing operation with `Rules.register`. A missing binding,
   duplicate or unsupported key never displaces another declaration.
2. At a full slice `?m v(n-1) … v0`, give `prepare` the observed solution
   object, the meta ID and the actual environment length. The compiler
   rechecks that object and follows the lambda binders. It accepts
   lengths 2 through 32 and requires an empty closure environment.
   A head and operand count select at most one action. The current
   definition must independently justify the action.
3. Keep the returned plan with that exact site. Drop the rule index
   after preparing the batch. `interpret` guards and executes the plan.
   `Null` requests ordinary evaluation with untouched state.
4. For the native experiment, compile `emit plan` and pass the resulting
   function the checker, the current environment and `operands plan`.
   The caller must check site identity and `valid plan st ~arity` before
   execution, with the actual length and exclusive evaluator access.
   Keep code and its operand table paired. Invalidate the pair when
   leaving that evaluator. Direct adoption requires TrustedEval. A
   failed compilation or guard uses ordinary evaluation.

## Share code across active sites

For a standalone batch, pass an immutable array of 1 to 512 plans to
`Batch.emit`. Compile the expression as an immutable array of
`Batch.code`. Keep both arrays private to this evaluator. At site
`i`, use `Batch.run (Iarray.get plans i) (Iarray.get code i) st env`.
A miss returns `Null`. A resource failure after entry propagates.
The same site identity, ownership and trust requirements apply.

During compilation the emitter sorts site indices by action and operand
instructions, emits one function per distinct sequence and restores
the original site order in the code array. Selecting code takes one
array access. The guard, current head and residual syntax belong to
the individual site. Once the guard passes, the generated function
receives the head and operands. This keeps the code independent of the
solution identities and terms. If a new action embeds another constant
in shared code, include that constant in the comparison key or pass it
through the guarded plan.

## Extending the compiler

Register a new head under an existing operation when possible. The
index has 1,024 directory entries and allocates one 512-byte page on
first use of a group of 64 IDs. Each head has eight operand counts.
Lookup uses two bounded indices. Keys outside these bounds decline.
The table belongs to preparation. Repeated evaluation reads neither
the table nor other sites' guards.

For a new semantic operation, add an action and its encoding in
`rules.ml`, the admission evidence in `prepare` and matching interpreted
and emitted behavior. Keep the shared operand schedule. It evaluates
right to left and constructs application arguments in source order.
Only a variable can bypass evaluation. If any operand can capture a
binding, allocate the ordinary fresh slice once per call. Transport
still runs the kernel's primitive implementation. No result is reused.

Add negative guard tests and compare live results, blockers, fuel and
depth with ordinary evaluation. The Agda models cover slot separation,
duplicate registration, operand order with failure and resolving a
shared schedule with each site's own operand table. They do not prove
the OCaml compiler or the native loader correct.
