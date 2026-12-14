# Port the native front end to the erased IR

[Decision 1338](1338_native_inductive_data.md) proposed that native code
consume the erased IR of the JavaScript and Wasm backend.
[Decision 1341](1341_compile_agda_to_javascript_and_wasm.md) confirmed the
properties native code needs, and `Erase.lift` now makes every function
first-order. This record fixes how the
[unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) moves from checked HIR to
that IR without losing a schedule or changing a published object by
accident.

## What stays and what moves

The unary compiler has three layers:

1. a **front end** that reads checked HIR, admits a program and recognizes
   its loop schedules;
2. the **plan**: registers, arithmetic, splits, arena cells and loops with
   their fuel, which the portable evaluator runs;
3. the **emitter**, which turns a plan into verified Cranelift code.

Only the front end changes. The plan, the evaluator, the emitter, the
bridge and their proofs stay as they are. An erased front end produces the
same plan type, so both front ends are checked against the same backends
and the same budgets.

## How the erased IR maps to the plan

| Erased IR | Plan |
| --- | --- |
| `Literal (Natural _)`, `Literal (Boolean _)` | literal words, refusing a natural of 2⁶² or more |
| `Primitive (Nat_add, …)`, `Nat_sub`, `Nat_mul`, `Nat_equal`, `Nat_less` | the checked arithmetic and the word comparisons |
| `Primitive (Nat_div_helper, _)`, `Nat_mod_helper` | the [division lowering](1306_estimated_division.md) |
| `Construct (Natural_zero \| Natural_suc \| Boolean_constructor _)` | words |
| `Construct (Tagged _)` with no field | the odd word 2·tag + 1 |
| `Construct (Tagged _)` with fields | an arena cell |
| `Construct (Record _)`, `Field` | a tuple of words and a projection by name |
| `Switch` of each kind | the natural, Boolean, tag and record splits |
| `If` | a Boolean split |
| `Let`, `Local`, `Constant`, `Call` of a non-recursive definition | inlining, as now |
| `Again` | the backedge of a tail loop |
| `Unreachable`, `Erased` | the unreachable result and the placeholder |

`Apply`, `Closure`, strings, characters, floats, words, `Foreign` and
`Lazy_record` are refused with a named reason until native code supports
them. Refusal is never a stub: the program fails to lower.

The erased IR already decides what HIR analysis has to rediscover. The
eraser removes irrelevant arguments and types, so the placeholders of
[decisions 1308](1308_irrelevant_arguments.md) and
[1315](1315_irrelevant_recursion.md) disappear. `Again` marks a self tail
call, and a definition's `loops` flag says that it has one. A `Call` of a
definition that calls itself other than by `Again` is a candidate for the
fold schedules.

## Stages

1. **Erased front end for straight code and tail loops.** Lower `lift`ed
   programs to plans: everything in the table, with tail loops from
   `Again`, including record and data state and arena cells. A program
   needing a fold schedule is refused by this front end. A caller selects
   the front end explicitly. The default stays HIR.
2. **Differential harness.** Run every program of the backend and command
   tests through both front ends. Where both accept, they must agree on
   every result and error, in both evaluators. Record every program only
   one front end accepts.
3. **Fold schedules.** Port the primitive recursion schedules one at a
   time: one seed, two seeds with older and recent answers, fixed, advancing
   and decreasing parameters, and recursive seeds and steps. Each port is
   its own increment, with its Agda model unchanged, because the model
   describes the plan, not the front end.
4. **Switch the default.** When the erased front end accepts every program
   the HIR front end accepts, make it the default. Compare the objects of
   every recorded program. Byte-identical objects are the expected outcome
   for most of them. A difference must be explained in the switching record
   and measured, for example a register order that changes instruction
   scheduling.
5. **Remove the HIR front end** and the admission helpers only it uses.

New work from decision 1338, such as folds over list spines, records as
data fields and printing data results, lands in the erased front end
first, because the IR names exactly the constructors and fields those
features need.

## Resource bounds

The erased front end charges one visit per expression and statement it
lowers, under the same limit of 256. Inlining a definition charges its body
again at each call, as the HIR front end does. The eight-loop limit, the
step budget and the arena bound are unchanged, because they belong to the
plan.

## Stages 1 and 2 as implemented

[`Nat_erased`](../../agda-oxide/semantics/jit/runtime/nat_erased.ml) lowers `Erase.lift`ed
programs to the plan. [`Nat_jit`](../../agda-oxide/semantics/jit/runtime/nat_jit.mli) gained
one additive hook: it publishes the plan type as `Nat_jit.Plan` and takes
an optional `?front_end` in `prepare`, `object_code`, `dump` and
`uses_arena`. Without it every operation reads checked HIR, so existing
objects and the CLIF snapshots stay byte-identical. The command line
selects the erased front end with `--front-end erased`.

Choices made while porting:

- **A tail loop is compiled at its call.** The HIR front end compiles a
  loop body after reading the whole caller. The erased one compiles it as
  soon as it meets the call, after lifting the enclosing arms' prefixes
  into the loop's setup exactly as the HIR front end does. The result
  shape, a word or a record, is then known to the code after the call,
  which a record result needs, without a second analysis of types.
- **A selector evaluates both branches.** The eraser turns a saturated
  selector such as `if_then_else_` into `If`, which evaluates only the
  chosen branch. The HIR front end reads the same selector as a strict
  call, and the command tests rely on an overflow in the discarded
  argument rejecting the input. The first harness run found exactly this
  divergence. The erased front end now evaluates the condition and both
  branches in the selector's argument order, and selects each word.
- **`Return` costs no visit of its own.** Its expression is charged, as a
  HIR body is through its term. Charging both doubled the cost of a chain
  of aliases and refused programs the HIR front end admits.
- **A tail call need not decrease.** The HIR front end requires one
  argument to descend on every backedge. `Again` comes from a checked
  definition, and the shared step budget bounds every loop, so the
  erased front end does not repeat that check.
- **`Field` uses its index.** Lane C added the position before this
  stage, so no name lookup remains.
- **A constructor whose fields are all erased is a word.** The HIR front
  end would allocate a cell for it or refuse it. Only the representation
  differs, and an entry still returns a natural or a Boolean.

The harness wraps `Nat_jit` in
[the backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) and every
`--nat` command in [the command tests](../../agda-oxide/bin/agx_test.ml).
Each prepared program also goes through the erased front end. Where both
accept, every call and batch, in both evaluators, and every `run` must
agree on each result and error, and each object, dump and build must end
the same way. `AGX_FRONT_END_REPORT=1` prints the counts and the
programs only one front end accepts. On the commit that adds it:

| Tests | Programs | HIR accepts | Erased accepts | Both |
| --- | ---: | ---: | ---: | ---: |
| Backend | 219 | 177 | 87 | 83 |
| Command | 42 | 40 | 23 | 23 |

No program that both accept disagrees on a result or an error, including
overflow, the step budget and arena exhaustion. Every program only the
HIR front end accepts (94 in the backend tests and 17 in
the command tests) is refused with `… recurses other than by a tail
call, which needs a fold schedule`: each is a primitive recursion for
stage 3. The erased front end alone accepts a chain of 253 aliases and
its untaken-arm variant (cheaper visits), a 65-argument helper (the HIR
front end limits helpers to 64 arguments) and a record parameter of `Σ`
under a type alias.

Stage 3 ports the fold schedules, and the refused programs above are
its acceptance list.

## Stage 3 progress

Each schedule lands as its own increment. The harness counts after each
one, as programs accepted by the erased front end (and by both) out of the
programs the HIR front end accepts, 177 in the backend tests and 40 in the
command tests:

| Increment | Backend | Command | No divergence |
| --- | ---: | ---: | --- |
| Stages 1 and 2 | 87 (83) | 23 (23) | yes |
| One seed, unchanged parameters | 140 (136) | 31 (31) | yes |
| Parameters with fixed strides | 165 (161) | 37 (37) | yes |
| Two seeds | 181 (177) | 40 (40) | yes |

**One seed, unchanged parameters.** A definition that calls itself other
than by `Again` and whose body splits on a natural parameter becomes the
one-seed loop of the HIR front end: the zero clause is the seed, computed
once under the call's guard, and the loop carries the remaining depth,
the index and the answer. Inside the successor clause a call of the
definition with its predecessor and every other parameter unchanged reads
the answer. As in the HIR front end, a Boolean split on a parameter the
call fixes to a literal settles before the natural split, a Boolean
literal may stand for a parameter an enclosing Boolean arm fixes to it,
and a successor clause that splits again on anything but a Boolean is
left to another schedule. Seeds and steps may call tail loops and other
folds, which become loops before this one or inside its body. 

**Parameters with fixed strides.** A recursive call may move a parameter
by a positive literal or by another parameter it passes unchanged, up
with `+` or `suc` and down with `∸`. The first recursive call of the step
fixes the strides, as the HIR front end's lookahead does, and every
recursive call is read without evaluating its arguments. Before the seed,
an increase checks the product of its stride and the depth and the
terminal sum under the call's guard. The step recovers each parameter at
its index: an increase from the terminal value with a bounded product, a
decrease from the original value with a capped product, so a decrease
that reaches zero stays there. 

**Two seeds.** A successor clause that splits its predecessor again has
seeds for zero and one, and every other parameter stays unchanged. The
recursive calls of the step decide the schedule before compiling, where
the HIR front end refines it on a second lowering: a step reading both
f(k) and f(k + 1) carries both and computes both seeds only for n ≥ 2, one
reading only f(k) steps by two from the seed its parity selects, and one
reading only f(k + 1) starts from the seed for one. Each input evaluates
only the seeds its schedule reaches.

With this increment the erased front end accepts every program the HIR
front end accepts in the backend and command tests. It also accepts four
programs HIR refuses: the alias chains, the 65-argument helper and the
record parameter of `Σ` listed above. Stage 4, switching the default, is
next.

## Stage 4: comparing objects

The harnesses also compare, for every program both front ends accept,
the host object of the backend tests and the object or CLIF dump of the
command tests, byte for byte. The first comparison found one difference:
a fold's seed that itself called a loop was guarded by the enclosing arms
as well as by the fold's active flag, adding one redundant split. The
HIR front end compiles a fold after reading its caller, with no enclosing
arms, so the erased front end now guards a seed by the active flag alone.
After that all 177 backend objects and all 39 command objects and dumps
are identical, and so are the nine programs of the
[natural suite](../bench/natural/README.md), so every recorded workload
runs the same instructions.

Lowering is slower. The [measurement](../bench/history/2026_12_14_erased_front_end/README.md)
puts it at 7 to 10 µs more per entry, three to six times the HIR front
end's, or 2 to 4% of native preparation. Most of it is `Erase.lower`
lowering the program twice to erase datatypes that no code inspects,
which native code does not need.

`Erase.lower` now records which datatypes each pass looks up when it
decides erasure, and skips the later passes when the first looked up none
of the datatypes they would erase, since they would repeat it. That holds
for every target. For the native suite lowering then costs 2 to 4 µs more
than the HIR front end, about twice as much, and native preparation is
within the noise of the measuring host. The remaining gap is the single
pass of `Erase.lower`.

With equal objects and preparation within noise, the command line now
uses the erased front end by default, and `--front-end hir` selects the
HIR front end until stage 5 removes it. The command-test harness now
compares each `--nat` command against the same command with
`--front-end hir`.

## Stage 5: removing the HIR front end

After a green CI run on the switched default, the HIR front end and the
admission helpers only it used left `nat_jit.ml`: about 1,600 lines of case
tree analysis, loop discovery and schedule refinement. `Nat_jit` keeps the
plan, the portable evaluator, the Cranelift emitter and their budgets, and
every operation takes its front end as `~front_end`, which callers pass as
`Nat_erased.front_end`. The `--front-end` option and both harnesses went
with it, since there is no longer a second front end to compare. Refusals
no longer carry the `erased front end:` prefix that told the two apart.

Tests that pinned a limit of the HIR front end now pin the erased one's:
helpers take any number of arguments within the visit budget, a chain of
254 aliases fits it, and a pair whose second field's type depends on the
first is two words.

## Open questions

- The eraser keeps an argument whose erasure it cannot decide
  syntactically. A native natural or Boolean must never be such a value, so
  the erased front end refuses `Erased` in a word position. The harness
  found no program that the HIR front end accepts and this refuses; the
  question stays open for programs outside the tests.
- Resolved: `If` now carries `written`, the selector's argument positions of
  the condition and the two branches. The erased front end evaluates them in
  that order, so where several fail it reports the same first failure as the
  HIR front end. [The native tests](../../agda-oxide/semantics/jit/runtime/nat_erased_test.ml)
  pin every pair of overflow, step budget and arena exhaustion for selectors
  that take their true branch, their false branch or their condition last.
