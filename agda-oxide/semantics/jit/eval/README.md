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

## Decide which sites to compile

Call `Admission.estimate` once per observed plan at preparation. Choose a
bounded recording window and count eligible hits and failed guards on
the same workload. Use measurements from the same evaluator, compiler
settings and code shape. Supply all prices in one integer unit of work,
such as retired instructions. For a hit, subtract the guarded native
cost from the cost of ordinary evaluation. For a
miss, charge only the work added before or during ordinary fallback.
For each candidate compute

```text
gain per window = hits × saving per hit − misses × extra cost per miss
site saving = future windows × gain per window − site setup
```

A positive offer gives its net saving and the first profitable number
of whole windows. No offer means the site stays on the ordinary path.
Pass no offer when measurements or a forecast are unavailable. Prices
and forecasts are local policy inputs. A bad forecast can waste work
but cannot authorize an invalid reduction.

For standalone compilation use `Batch.emit_selected ~limit ~fixed`.
It takes at most 512 (plan, offer) pairs. Each site costs one slot.
With independent prices it picks the highest positive savings, using
earlier sites to break ties. When embedding a leaf in a body already
chosen for compilation, the offer for that leaf alone can gate `emit`.

For shared code, pass `~schedule_cost` to the same operation. The
callback receives the rule and the ordered input instructions once
per distinct schedule with positive offers. Charge only marginal site
work in `setup`. Put the cost of generating each function in
`schedule_cost` and common compilation and loading costs in `fixed`.
The site break-even window excludes the latter two charges.

```text
schedule saving = sum of selected site savings − cost of this function
batch saving = sum of selected schedule savings − fixed cost
```

The selector maximizes the saving under the slot limit and emits only
with a strictly positive batch saving. Two sites worth 6 and 7 can
jointly cover a function costing 10 and a fixed cost of 2. Either site
alone would decline. Unknown site costs can withhold the offer. A
negative schedule price declines the entire batch. An inaccurate
forecast never relaxes a guard or changes evaluator fuel.

The priced path scans all candidates, then sorts only positive sites
by action and input instructions. It reuses this ordering to emit
code. When slots suffice, each profitable group can be accepted in
full. Under contention, try the highest gains first. Subtract the
highest excluded gain from each chosen site. If the remaining savings
still cover each selected group's charge, the choice is optimal.
Otherwise compare combinations of ranked prefixes, including skipping
a group. Singletons pay their charges before ranking.

For `n` candidates, `p` positive sites and `L` slots, admission and
grouping take O(n + p log p) work for the bounded operand count. The
exact fallback adds at most O(p L) work and O(g L) scratch for `g`
competing groups. All counts are bounded by 512. Dispatch has no
pricing step.

A successful batch returns original site indices and a compact source
table. Pair code slot `j` with the plan at `Iarray.get indices j`
during installation. Leave skipped sites uninstalled. Discard the
prices, ranking and indices after installation. Guards and the ordinary
fallback still apply. See the [site pricing experiment](../../../../.x/bench/history/2026_12_14_eval_jit_admission/README.md)
and [shared schedule measurements](../../../../.x/bench/history/2026_12_14_eval_jit_schedules/README.md).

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

## Eliminate repeated maxima on observed rigid inputs

A compiler for straight-line checker bodies can specialize already
resolved applications of the primitive `Level_max`. Keep its existing
checks on the operation, the solution chain, definition visibility,
available depth, evaluation mode and immutable environment layout.

1. Sample the current environment with `Rigid_maximum.observe`. Keep
   one integer per slot for at most 32 slots. The profile retains
   no semantic values. Matching bare rigid identifiers suggest a
   runtime test. They cannot establish the result of that test.
2. Supply `Rigid_maximum.plan` with the hints and an array parallel to
   the body. Write `Some (i, j)` for a maximum over two input slots,
   `None` for everything else. The planner prices the unordered pair
   once via `admit ~uses`, including reversed and nonadjacent uses.
   Include the costs of branches and fallback when estimating savings.
3. Keep ordinary instructions where there is no accepted use. For
   each accepted pair, bind `Rigid_maximum.emit_guard use` once at its
   first occurrence, in the scope of the current `_aN` inputs. Reuse
   the boolean for subsequent uses of that guard in this activation.
   The interpreter can use `Rigid_maximum.holds` on the live operands.
4. On success return the original left input. The maximum of the
   very same bare rigid block forces nothing, compares by identity
   and returns that block. On a miss execute the original maximum with
   its original order and nesting at **each** use. Two separate bare
   rigid blocks with equal identifiers cost two comparisons with fuel.
   A solved or blocked meta may do additional work. No previous
   result or step count is replayed.

The [Agda model](rigid_maximum.agda) describes the two comparisons
for equal bare identifiers and repeated uses with intervening fuel
changes. The implementation tests also cover live shape changes,
planner limits, shared fees and exhaustion.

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
