# Port the native front end to the erased IR

[Decision 1338](1338_native_inductive_data.md) proposed that native code
consume the erased IR of the JavaScript and Wasm backend.
[Decision 1341](1341_compile_agda_to_javascript_and_wasm.md) confirmed the
properties native code needs, and `Erase.lift` now makes every function
first-order. This record fixes how the
[unary compiler](../../agda-oxide/jit/nat_jit.ml) moves from checked HIR to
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

## Open questions

- The eraser keeps an argument whose erasure it cannot decide
  syntactically. A native natural or Boolean must never be such a value, so
  the erased front end refuses `Erased` in a word position. Whether this ever
  rejects a program the HIR front end accepts is a question for the
  differential harness.
- `Field` currently names a record field. Lane C is adding the field index,
  which removes the name lookup.
