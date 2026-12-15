# Defer the operands a clause may discard

The evaluator in [`eval.ml`](../../agda-oxide/semantics/core/eval/eval.ml)
evaluates every operand of an application before it runs the callee's case
tree. A recursive call that is duplicated into operands that the callee
ignores therefore costs exponential work:

```agda
select : {A : Set} → Bool → A → A → A
select true x _ = x
select false _ y = y

f : Nat → Nat
f zero = zero
f (suc n) = select true (f n) (f n)

test : f 30 ≡ 0
test = refl
```

Agda 2.8.0 checks `f 30` in 0.06 s. The release `ag2o` from `main`
needed 2.08 G instructions at `f 20` and exhausted the default step budget
after 64 G instructions at `f 30`. The same pattern blocked the longest
increasing subsequence playground example in
[`1296_playground_examples`](1296_playground_examples.md).

## Options

**Thunks in values.** A `VThunk` constructor, or a mutable cell inside
`value`, gives full call-by-need. Values are matched in about 1,800 places
across `core` and `elab`, and many of those matches end in `_ ->`. A
thunk reaching one of those arms would be classed silently as some other
value. A forced cell would also be mutable state inside values that
checked-import snapshots publish to other domains. A thunk forced inside a
unification trial could retain a value computed from a metavariable
solution that the trial later rolls back. Every thunk would then need to
record its metavariable reads or be forced before a trial ends. This option
is not taken in this step.

**Sharing equal operand syntax.** Evaluating structurally equal operands
once would make the example linear. It would not help
`select true (f n) (g n)`, where the expensive operand is discarded rather
than duplicated. Agda does not do this either.

**Demanded operands of one call.** This is the option taken. When a
function has a clause that ignores an argument, a call to it walks the
function's case tree with its operands deferred. Each operand is evaluated
at most once, and only when the walk splits on it, the selected leaf reads
it, or the call needs the ordinary path. The deferred cells live for one
call. They are never stored in a value, in the state or in another domain.

## Decision

[`Term.compile_call`](../../agda-oxide/semantics/core/term/term.ml) gives an
installed tree a `Demand_call` plan when some leaf neither splits on nor
reads an argument. The plan mirrors the nodes `run` passes without
evaluating a term, namely `Bind`, `Bound (Var i)` and `Split`, and gives
each leaf the mask of environment cells that its body reads. Any other
node becomes `Demand_stop`. A function that fits another plan, such as a
field call or a family call, keeps that plan. A copattern helper with a
demand plan can still be linked as a pair member.

The evaluator looks for a demand head only inside a leaf of a function
whose tree contains a call that may benefit. Such a call has a
`Demand_call` head and an operand at a discardable position that costs
work. Every function answers this once, the first time one of its leaves
runs. The answer is cached in `global.demand_sites` and only affects
speed. Inside such a leaf, `st.demand_depth` is positive. An application
then checks its head before it evaluates an operand that may cost work.
Variables, constructors, literals, lambdas, metavariables, sorts, and
definitions other than functions without a stored constant are evaluated
immediately. Deferral is disabled in the projection mode, under operand
capture, under call inference and while rewrite rules are active. Each
of these keeps the exact ordinary order.

The walk is `demand_run`:

- A split forces its cell and accepts a constructor or a numeral, as
  `run` does. Every other scrutinee, a missing branch, a missing argument,
  the diagonal leaf and `Demand_stop` evaluate every remaining operand from
  right to left. They then make the ordinary call. A split charges no step,
  so the repeated walk charges nothing twice.
- A leaf evaluates the cells in its mask and any surplus operands at the
  caller's depth, as the ordinary order does. It then enters one level and
  runs `case_body`, or the one-step aliasing leaf of `run`'s branch. It
  charges the same step and depth as `run`.
- A cell outside the mask holds `VDef (erased, [])`. Unread path bindings
  already use that value. Closures built by the leaf can capture it, but
  their bodies never read it.

## Invariants

- **Values and diagnostics.** A leaf environment differs from the ordinary
  one only in cells that the leaf never reads. The reads include binder
  tactics, which read every cell, and open transport levels. The
  [specification](../../agda-oxide/semantics/core/eval/eval.agda) module
  `DemandedOperands` proves, for a first-order model with binders, that
  environments that agree on the cells a term reads give the same result.
  Replacing the cells outside a mask therefore preserves the value. This is
  a specification proof about the model, not a refinement proof of
  `eval.ml`. The native tests compare deferred and eager evaluation on
  ready, stuck and metavariable-blocked calls, including the readback.
- **Metavariables, trails and trials.** A cell is forced only during the
  evaluation that created it. `eval` neither depends on `unify` nor calls
  back into the elaborator, so no solution changes while a cell is live.
  No trial can roll back the value of a cell.
- **Steps and depth.** A discarded operand costs no step. Every other
  operand costs what it cost before, once. A forced cell is evaluated
  once, and a later read of it costs nothing. Discarding can only lower the
  step count, so a check that ran out of budget can now finish. The fallback
  forces a split's scrutinee a second time in `run`. When that scrutinee is
  a blocked call, `force` repeats its cheap blocker test.
- **Domains.** Cells and the `unread` constant are allocated per call or
  immutable. Plans are immutable tree evidence stored like the other call
  plans. `demand_sites` lives in the state's own global records, which a
  fork copies, and a fork starts with `demand_depth = 0`. A probe that
  added a global `ref` counter to `eval.ml` was rejected as non-portable
  until it used `Atomic`, so the compiler still checks these contracts.
- **Exhaustiveness.** No value constructor is added. The walk recognizes
  two value shapes and sends every other value to the ordinary split code.
  It does not handle them itself.
- **Exceptions.** `demand_depth` is restored when a leaf raises. Deferred
  cells are discarded with the call.

## Evidence

The [measurements](../bench/history/2026_12_14_demanded_operands/README.md)
compare release builds of `caea863b` with and without this change.

- The example's baseline exhausted the budget at `f 30` after 64.0 G
  instructions. The candidate checks `f 30`, `f 60` and `f 1000` in
  52–54 M instructions. The original longest increasing subsequence
  clause from 1296 now checks in 95.6 M instructions. The baseline
  exhausted the budget on it after 73.1 G.
- Runs interleaved with the baseline retired 0.26% more instructions on
  `Cubical.Data.Int.Properties` and 0.13% more on
  `Cubical.Algebra.AbGroup.Base`. Small owned fixtures pay a fixed
  1.5 M, or about 3%, for planning and the site scan.
- `Cubical.Algebra.Group.GroupPath` still exhausts both the default
  budget and a budget of 1,000,000,000 steps. In interleaved runs that
  recorded the peak footprint, its peak memory was 4.8% lower than the
  baseline's. An earlier reading of 682 MB for the baseline against
  1,445 MB was a measurement artifact. A sample points at GC,
  unification trials, readback sharing and termination checking rather
  than discarded operands.
- A differential covered 186 sampled Cubical modules, including four
  that depend on `GroupPath`. Every module gave the same first output
  line and exit status with both builds: 173 checked and 13 failed.
  The other 1,071 modules were not run.
- The core, elaboration and `.x/fixtures` suites pass. `eval.agda` checks
  with Agda 2.8.0 and with `ag2o check --safe` in all four evaluation
  modes.

Dispatch at every application cost 3.9–5.9% more instructions on
`Int.Properties`. That is why dispatch is limited to leaves with demand
sites.

## Open questions

- Constructor fields are still evaluated eagerly. `fst (a , b)` evaluates
  `b`. Laziness there needs value thunks.
- The projection mode keeps `Case_projection` and eager operands.
- A function first run before a callee is installed keeps a stale
  `Sites_absent` answer. It is slower, but its results are unchanged.
- `Split_literal` and non-variable `Bound` nodes stop the walk.
