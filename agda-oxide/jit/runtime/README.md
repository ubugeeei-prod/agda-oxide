# RuntimeJIT and checked entry execution

Start with a checked module and an entry. The [CLI](../../bin/cli.ml)
selects a path according to the inputs.

| Command | Implementation | What the caller gets |
| --- | --- | --- |
| `run`, `run --arg`, optional `--vector` with `--arg` | [`Runtime_jit.run` or `Runtime_jit.specialize`](runtime_jit.mli) | A scalar or the selected result of a Boolean residual. |
| `run --nat` | [`Nat_erased.front_end`](nat_erased.mli) → [`Nat_jit.prepare` and `batch`](nat_jit.mli) | Results from one prepared handle for the batch. |
| `build --nat`, `build object --nat`, `dump clif --nat` | The same plan through [`Lower_unary`](../../aot/lower_unary.mli) | An [AOT artifact](../../aot/README.md) or a diagnostic dump. |

Unary execution uses the plan produced from the current checked entry.
Object generation and CLIF rendering belong to the AOT package.
Account for preparation separately from repeated calls and
keep [checker costs](../README.md) separate.

## Execution paths

Start from the [checked snapshot](../../semantics/check/README.md) that
owns the entry number. A number can be reused in a later snapshot.
Choose the library by the argument type and the output the caller needs.
The [package overview](../README.md) lists the dependencies of each path.

### Scalar and Boolean inputs

Link `agx-jit.runtime`. [`Runtime_jit`](runtime_jit.mli) uses the
[scalar traversal](../../semantics/scalar/scalar.mli) to admit a closed
computation or reduce both cases of a Boolean index. The
[nonempty vector path](nonempty.mli) binds checked projections to
the current head and length. A known index selects one value. A
symbolic index can retain both tagged values.

```ocaml
let prepare_selector checked ~entry =
  let session = Runtime_jit.session checked in
  Runtime_jit.prepare session ~entry
```

On `Ok code`, use `Runtime_jit.call code input` for each Boolean.
`Runtime_jit.origin code` returns the pinned snapshot and entry.
Keep the session outside the helper to reuse its cache across
preparations. It has sixteen slots indexed by the low four bits of
the entry number. A hit checks the full entry and the projection
mode. Eviction replaces the slot while previously returned handles
remain usable.

### Natural inputs

Link `agx-jit.runtime.erased` and `agx-jit.runtime.natural`. The
[erased front end](nat_erased.mli) lowers the entry and reachable
helpers to a [unary plan](nat_jit.mli). Its registers hold words.
Instructions express checked arithmetic, splits, loops and arena
operations. Execution and object generation consume this representation.

```ocaml
let prepare_batch checked ~entry ~native =
  Nat_jit.prepare ~front_end:Nat_erased.front_end ~native checked ~entry
```

On `Ok code`, use `Nat_jit.call code n` or
`Nat_jit.batch code inputs`. The handle owns its plan and keeps no
executable mapping. Each batch reuses private registers and arena storage.
Query `Nat_jit.kind checked ~entry` to distinguish a natural result from
a Boolean encoded as 0 or 1.
`Nat_jit.code_size code` reports zero generated machine-code bytes.

The default path specializes eligible loops in OxCaml. The existing
`~native:false` request runs the original evaluator without shortcuts.
An unsupported program, overflow or exhausted budget returns an error.
A failed batch exposes no prefix of its results. Execution never supplies
evidence to the [checker](../../semantics/core/README.md#evaluator-modes).

### Summarizing a loop at entry

[`Nat_jit_fold`](nat_jit_fold.ml) checks the countdown, index,
accumulator, temporaries and backedge against the live register file.
Only a zero starting index and a recognized, effect-free step qualify.
The summary covers at most the remaining fuel and always leaves a live
iteration. That iteration writes the temporaries and can still overflow
at zero fuel. The zero arm, nested loops and continuation run normally.

Sums of indices, constant increments, remainders and descending arithmetic
progressions take constant work for the prefix. Products still check each
multiplication. Any other shape uses the original loop.

For a loop batch with at least 32 inputs, 128 slots point into the batch's
successful prefix. Reuse requires an equal input at the stored position.
The table dies with the batch and never holds a failed result. See the
[measurements](../../../.x/bench/history/2026_12_28_unary_execution/README.md)
for the cost on distinct inputs and unrecognized loops.

## Running a checked entry

`ag2o run FILE` checks the module and returns its closed builtin Bool or Nat
`main` directly. The shared scalar traversal checks both arms, enforces the
256-visit limit and rejects an out-of-range natural intermediate before
returning a value. Both backends decline Boolean lowering if an active
rewrite rule can change a builtin Boolean constructor. A closed result needs
no executable mapping. Closed natural entries support earlier first-order
functions, exhaustive zero/successor splits and decreasing self calls.
See the [recursive sum example](../../aot/README.md#first-order-natural-functions)
for a program accepted by both `run` and `build`.

`ag2o run --arg true FILE` supplies an explicit Boolean to a unary `main`.
The command specializes at that known input. A caller with an unknown Boolean
can request `Runtime_jit.specialize ~argument:None` for a residual constant or a
single Boolean selection. Nested Boolean cases compose as two-bit truth
tables. The indexed result may use a checked family such as:

```agda
F : Bool → Set
F false = Nat
F true  = Bool

main : (b : Bool) → F b
main false = 42
main true  = false
```

The checked result at each index supplies the representation used for that
branch. Admission checks the constructor layout, family, and both branch
bodies. The natural arms support bounded scalar arithmetic.
For a `Bool → Nat` definition with one body, successful natural
lowering establishes that the body is independent of the Boolean binder.
The JIT reuses that result at both indices and charges both traversals
against the visit limit. Distinct natural arms can also share a closed
operand. For example, when the arms compute `k + 1` and `2 * k`, the
second use of `k` reuses its checked value and consumes its recorded visit
cost. Each arm still performs its own arithmetic and range checks. A second
admitted shape is a projection from a successor-indexed vector:

```agda
main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main false _ = zero
main true (cons x _) = x
```

With `ag2o run --arg true --vector 7,8,9 FILE` the result is `7`. The input
boundary validates every decimal Nat and retains the head and element count.
The checked constructor indices identify the hidden `n` with the predecessor
of that count. Each Boolean branch can return a literal, the head, `n` or
`suc n`. Ordinary checked projection helpers can contribute those results,
including the level-polymorphic standard-library definitions below.

```agda
open import Data.Vec.Base using (Vec; length; head)

main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main false xs = length xs
main true xs = head xs
```

The JIT follows the actual case trees. Helper applications and the closed
solutions of inferred arguments share the 256-visit budget with both branches.
A vector preparation session reuses those two projections across inputs.
When the observed results change, it binds a new pair of values. Calling a
retained vector handle selects one of that handle's two values.
[Projection model](nonempty.agda)

Each prepared handle stores the tagged result at each Boolean index.
A call selects one value even when the two indices have different result
types. Both [`Runtime_jit.call` and `Runtime_jit.interpret`](runtime_jit.mli)
carry a compiler-checked zero-heap-allocation contract.

## Compiling a natural function at runtime

Run `ag2o run --nat 0,2,7 sample.agda` on this module to print 0, 2 and
47 on successive lines.

```agda
module sample where
import Agda.Builtin.Nat as N

square : N.Nat → N.Nat
square x = N._*_ x x

main : N.Nat → N.Nat
main n = N._-_ (square n) 2
```

The [natural runtime](nat_jit.mli) lowers an explicit unary `Nat → Nat`
entry once and passes each number as a runtime argument. It supports
representable literals, zero, successor, addition, truncated subtraction,
multiplication, division, closed definitions and helpers with any number of
arguments. Functions can split on zero and successor, including nested
patterns. Both arms and helper bodies share a budget of 256 visits. Active rewrite rules on those heads are refused.
Overflow on the selected path rejects the batch before output. An entry may
use transparent aliases for the builtin datatypes or the whole function type.

For example, replace `main` above with the following clauses.
The inputs `0,2,7` now give `7,1,36`.

```agda
main : N.Nat → N.Nat
main N.zero = 7
main (N.suc n) = square n
```

### Booleans

Helpers may take and return the builtin `Bool`. Inside a natural
function a Boolean is the word 0 or 1, so a split on it selects an arm
like a natural split. `N._<_` and `N._==_` compare naturals. The entry
may return a Boolean, as in `main : N.Nat → Bool`. Then `ag2o run --nat`
and the linked executable print `true` or `false` on each line, and
`agx_entry_nat` returns 1 or 0. Errors keep their statuses and codes.
[Entry results](../../../.x/decisions/1320_boolean_entries.md)

```agda
open import Agda.Builtin.Bool using (Bool; true; false)

pick : Bool → N.Nat → N.Nat → N.Nat
pick true a b = a
pick false a b = b

main : N.Nat → N.Nat
main n = pick (N._<_ n 10) (N._*_ n n) (N._+_ n 1)
```

For inputs 0, 3, 9 and 10 both commands print 0, 9, 81 and 11. Both
arguments of `pick` are computed, so an overflow in either rejects the
batch. A primitive recursion may split on a Boolean parameter in its
step or seed, and recursive calls may pass the matched constructor. A
split before the recursion position needs a literal argument at the
call. [Boolean folds](../../../.x/decisions/1335_boolean_fold_splits.md)
[Representation](../../../.x/decisions/1317_boolean_words.md) · [Measurements](../../../.x/bench/history/2026_12_14_boolean_words/README.md)

### Enumerations

A datatype whose constructors have no fields, such as
`data Light : Set where red amber green : Light`, is a word: the
constructor with ordinal o is 2o + 1. A case tests the words in turn.
Helpers may take and return such values, and loops carry them.
[Data constructors with fields](#lists-and-other-data) use an arena
as described in [decision 1338](../../../.x/decisions/1338_native_inductive_data.md).
[Measurements](../../../.x/bench/history/2026_12_14_enumerations/README.md)

### Lists and other data

A constructor with fields allocates a cell in an arena that belongs to
one input. Tail loops can build and walk lists, and a case reads the
fields of the cell it selects.

```agda
open import Agda.Builtin.List using (List; []; _∷_)

build : N.Nat → List N.Nat → List N.Nat
build N.zero acc = acc
build (N.suc k) acc = build k (k ∷ acc)

total : N.Nat → List N.Nat → N.Nat
total acc [] = acc
total acc (x ∷ xs) = total (N._+_ acc x) xs

main : N.Nat → N.Nat
main n = total 0 (build n [])
```

```sh
ag2o run --nat 0,5,100 sample.agda
ag2o build --nat -o walk sample.agda
./walk 0,5,100
```

Both print 0, 10 and 4950. Each input gets a fresh arena of 1 MiB.
Choose another power of two from 16 bytes to 1 GiB with
`--arena-bytes N`. The source cannot request memory. A run that needs
more stops with status 3 and prints nothing. If an earlier operation
overflows, both backends report the overflow first. A field must be a
natural, a Boolean or another data value. A fold over a list spine, such as
`sum (x ∷ xs) = x + sum xs`, is not compiled yet.
[Design](../../../.x/decisions/1338_native_inductive_data.md) · [Measurements](../../../.x/bench/history/2026_12_14_list_arena/README.md)

### Small records

A helper may take and return a record with one constructor and fields
of type `Nat`, `Bool` or another such record, up to eight words in all.
Parameters are substituted into the field types, so `Σ N.Nat (λ _ → N.Nat)`
and the standard library's `_×_` qualify. A field whose type depends on
an earlier field does not. The lowering keeps a record as a tuple of
words. Constructors and projections emit no code, and a split on a
record binds its fields.

```agda
record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public using (fst; snd)

divmod : N.Nat → Pair
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9

main : N.Nat → N.Nat
main n = N._+_ (fst (divmod n)) (N._*_ (snd (divmod n)) 1000)
```

For inputs 7 and 42 both commands print 7000 and 2004. When both arms
of a split return records, each word is selected separately. A
recursive helper may take records: a tail loop carries their words as
loop state, and a primitive recursion may keep one fixed. Both tail loops and primitive recursions
with a single base case can return a record. The entry still takes a
natural.

For example, keep the two consecutive Fibonacci numbers together.
Replace `divmod` and `main` above with these definitions.

```agda
advance : Pair → Pair
advance p = snd p , N._+_ (fst p) (snd p)

fibs : N.Nat → Pair
fibs N.zero = 0 , 1
fibs (N.suc k) = advance (fibs k)

main : N.Nat → N.Nat
main n = snd (fibs n)
```

Both fields read the previous pair. Input 10 returns 89 in ten steps.
Input 90 overflows when computing the second field. A fold with two
separate base cases still needs a scalar result.

[Record folds](../../../.x/decisions/1377_record_folds.md) ·
[Record loops](../../../.x/decisions/1324_record_loops.md) · [Parameters](../../../.x/decisions/1331_parameterized_records.md)
[Representation](../../../.x/decisions/1322_small_records.md) · [Measurements](../../../.x/bench/history/2026_12_14_small_records/README.md)

### Division

The checked `div-helper` and `mod-helper` builtins from
`Agda.Builtin.Nat` divide naturals. Save this module as `digits.agda`.

```agda
module digits where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main n = N._+_ (N._*_ (N.div-helper 0 9 n 9) 100) (N.mod-helper 0 9 n 9)
```

```sh
ag2o run --nat 0,7,42,12345 digits.agda
ag2o build --nat -o digits digits.agda
./digits 0,7,42,12345
```

Both print 0, 7, 402 and 123405. The call
`div-helper k m n m` computes `k + n / (m + 1)`. With `k` zero,
`mod-helper 0 m n m` computes `n mod (m + 1)`. Other last
arguments split on `n ∸ j` and divide the remaining distance. Only
the selected sum can overflow. Division takes no recursion steps.

Any argument may be a runtime value. The runtime uses integer division.
In AOT objects a literal `m` compiles to a multiplication by a precomputed
reciprocal. Object code divides by
a runtime `m + 1` from a corrected floating estimate, without a trap
site. A program may contain at most eight such divisions. A quotient
and a remainder of the same operands count separately.

The standard library's `_/_` and `_%_` also compile, because a helper
may take [irrelevant arguments](../../../.x/decisions/1308_irrelevant_arguments.md)
such as their `NonZero` instance. Pass the library to both commands.

```agda
open import Data.Nat.Base using (ℕ; suc; _/_)

main : ℕ → ℕ
main n = 1000 / suc n
```

```sh
ag2o run --include STDLIB/src --nat 0,1,9,999 sample.agda
```

This prints 1000, 500, 100 and 1. Recursive helpers may take irrelevant
arguments too. Loops do not carry them, so `sum tt 0 n` for
`sum : .⊤ → N.Nat → N.Nat → N.Nat` compiles to the same object as the
same function without its first argument.
[Recursion through irrelevant arguments](../../../.x/bench/history/2026_12_14_irrelevant_recursion/README.md)
[Proof](nat_jit.agda) · [Literal measurements](../../../.x/bench/history/2026_12_14_literal_division/README.md) · [Runtime measurements](../../../.x/bench/history/2026_12_14_runtime_division/README.md)

Use `Nat_jit.batch` to get a fresh array of results for up to 4,096
inputs from one prepared handle. The portable backend reuses its
registers within a batch. A failed batch returns only the error.

The [case measurements](../../../.x/bench/history/2026_12_14_natural_cases/README.md)
compare one batch with repeated use of a prepared function.

The [failure model](nat_jit.agda) shows how
one overflow flag represents the first failed bound check.
The historical [retired instruction measurements](../../../.x/bench/history/2026_12_15_runtime_jit_calls/README.md)
separate preparation, first use and reuse. The same batch size can favor
different backends depending on which branch executes. The earlier
[CPU timings](../../../.x/bench/history/2026_12_14_unary_jit/README.md)
measure repeated individual calls.

Keep a prepared handle paired with its checked revision. The erased
unary path resolves helper calls during lowering. A new snapshot can
assign the same entry number to a different computation. The
[revision test](nat_jit_test.ml) alternates calls on two retained handles
after changing a helper and checks recovery after a failed batch.

### Runtime tail calls

Save this module as `fib.agda`.

```agda
module fib where
import Agda.Builtin.Nat as N

fib : N.Nat → N.Nat → N.Nat → N.Nat
fib a b N.zero = a
fib a b (N.suc n) = fib b (N._+_ a b) n

main : N.Nat → N.Nat
main n = fib 0 1 n
```

```sh
ag2o run --nat 0,1,10,50 fib.agda
ag2o build --nat -o fib fib.agda
./fib 0,1,10,50
```

Both commands that run the program print 0, 1, 55 and 12586269025.
The entry can call itself in tail position or reach tail-recursive
helpers as above. Every recursive call must pass a
predecessor obtained by matching the same argument position. The other
arguments may change together. The loop carries up to 63 arguments
and a counter shared by all loops, allowing 4,096 steps per input.
A base case reached after the last call still runs. An overflow while
computing the next arguments takes precedence over exhaustion.

[Loop checks and measurements](../../../.x/bench/history/2026_12_14_tail_calls/README.md)

### Primitive recursion

Save this module as `factorial.agda`.

```agda
{-# OPTIONS --safe --without-K #-}
module factorial where
import Agda.Builtin.Nat as N

main : N.Nat → N.Nat
main N.zero = 1
main (N.suc k) = N._*_ (N.suc k) (main k)
```

```sh
ag2o run --nat 0,5,20 factorial.agda
ag2o build --nat -o factorial factorial.agda
./factorial 0,5,20
```

Both runs print 1, 120 and 2432902008176640000 on separate lines.
Adding 21 to the batch causes overflow and leaves standard output empty.

The successor clause may use the result at the immediate predecessor
inside a larger expression. The compiler computes each result once,
starting at zero. The same 4,096-step limit applies per input.
Each `N.suc k` for a matched predecessor `k` reuses the value that
was matched, or the loop's next index. It needs no range check.

[Loop invariant](nat_jit.agda) · [Measurements](../../../.x/bench/history/2026_12_14_primitive_recursion/README.md)

### Two preceding answers

Save this direct Fibonacci definition as `sample.agda`.

```agda
module sample where
import Agda.Builtin.Nat as N

fib : N.Nat → N.Nat
fib N.zero = 0
fib (N.suc N.zero) = 1
fib (N.suc (N.suc n)) = N._+_ (fib (N.suc n)) (fib n)

main : N.Nat → N.Nat
main n = fib n
```

```sh
ag2o run --nat 0,10,90 sample.agda
ag2o build --nat -o fib sample.agda
./fib 0,10,90
```

Both print 0, 55 and 2880067194370816120. Input 91 overflows.
The loop keeps two answers, so computing the 90th takes 89 steps.
Zero and one run only their own clauses. For larger inputs Fibonacci
needs both seeds. Other functions may need just one. For example,
replace the three clauses above with the following.

```agda
fib N.zero = 3
fib (N.suc N.zero) = 7
fib (N.suc (N.suc k)) = N._+_ k (fib k)
```

Now input 4 reaches 2 and then 0, returning 5 in two steps. Input 5
reaches 3 and then 1, returning 11. Even inputs never evaluate the
odd seed. If the recursive call is instead `fib (N.suc k)`, every
positive input reaches 1. Any other arguments must stay fixed.
The 4,096 steps per input cover the selected chain and its helpers.

[Rolling measurements](../../../.x/bench/history/2026_12_14_second_order/README.md) · [Single predecessor measurements](../../../.x/bench/history/2026_12_14_single_answer/README.md)

### Fixed parameters

A directly called helper can take extra natural arguments if they stay
fixed across recursive calls. In `power.agda` the base stays fixed
while the exponent counts down.

```agda
{-# OPTIONS --safe --without-K #-}
module power where
import Agda.Builtin.Nat as N

pow : N.Nat → N.Nat → N.Nat
pow b N.zero = 1
pow b (N.suc k) = N._*_ b (pow b k)

main : N.Nat → N.Nat
main n = pow n n
```

```sh
ag2o run --nat 0,2,3,15 power.agda
ag2o build --nat -o power power.agda
./power 0,2,3,15
```

Both runs print 1, 4, 27 and 437893890380859375 on separate lines.
The empty product is 1. The result for 16 exceeds the supported range.
The decreasing argument may come before, between or after the fixed
parameters. Every recursive call must use its immediate predecessor.

For powers of two, replace the last clause with `main = pow 2`.
Both backends supply the exponent at runtime. The same commands then
print 1, 4, 8 and 32768. The forms `main n = pow 2 n` and
`main = λ n → pow 2 n` produce [the same code](../../../.x/bench/history/2026_12_14_unary_bodies/README.md).

### Advancing parameters

Save this definition as `sample.agda`. The sum starts at 3 and includes
both endpoints. The first argument increases while the second decreases.

```agda
module sample where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat → N.Nat
sum a N.zero = a
sum a (N.suc k) = N._+_ a (sum (N.suc a) k)

main : N.Nat → N.Nat
main n = sum 3 n
```

```sh
ag2o run --nat 0,2,4096 sample.agda
ag2o build --nat -o sum sample.agda
./sum 0,2,4096
```

Both runs print 3, 12 and 8402947. At 4097 the loop exceeds its
step budget. For input n the loop starts with the answer at 3 + n
and adds 3 + n − 1 down through 3. The terminal addition must fit
even if the base clause ignores its argument. A skipped branch
performs no addition.

Each extra parameter of a single-predecessor recurrence can stay fixed
or change by a positive constant or a fixed parameter. To increase it, write nested
successors, `N._+_ a 3` or `N._+_ 3 a`. Every use of the recursive result must make the same
updates. The two-predecessor form requires fixed parameters.
The [Agda proof](../../../.x/decisions/1269_mixed_strides.md) covers the
order and values of mixed parameters and the steps spent on each input
after the initial range checks.

For example, replace `N.suc a` in the recursive call with `N._+_ a 3`
and set `main n = sum 2 n`. The same commands now sum 2, 5, 8 and so on,
printing 2, 15 and 25180162. The compiler checks `3 * n` and `2 + 3 * n`
before evaluating the base clause. A skipped call spends no steps and
cannot report an overflow. See the [stride measurements](../../../.x/bench/history/2026_12_14_strides/README.md).

To choose the step at runtime, replace the definitions after the import
with the following. Here `d` stays fixed for a single call to `series`.

```agda
series : N.Nat → N.Nat → N.Nat → N.Nat
series a d N.zero = a
series a d (N.suc k) = N._+_ a (series (N._+_ a d) d k)

main : N.Nat → N.Nat
main n = series 2 n n
```

For inputs `0,2,4096` the results are 2, 12 and 34368135170. A step of
zero repeats the same term. Several parameters can share a step. The
step cannot depend on the decreasing index or on a changing argument.
[Runtime stride checks](../../../.x/bench/history/2026_12_14_runtime_stride/README.md)

To decrease the parameter, use the following successor clause and entry.
Keep the same type signatures and zero clause.

```agda
series a d (N.suc k) = N._+_ a (series (N._-_ a d) d k)
main n = series 17 n n
```

For `0,2,5,4096` both backends print 17, 45, 38 and 17. Subtraction
stops at zero. For input 5 the terms are 17, 12, 7, 2, 0 and 0.
The compiler can reconstruct every term even when the total decrement
exceeds a machine word. Source arithmetic retains its overflow checks.
[Proof and measurements](../../../.x/decisions/1279_decreasing.md)

[Measurements](../../../.x/bench/history/2026_12_14_advancing/README.md) · [Native subtraction and linked execution](../../../.x/bench/history/2026_12_14_exact_difference/README.md)

### Using a recursive result

The entry can continue computing after an unconditional call to a
recursive helper. For example, replace the last clause of `power.agda` with

```agda
main n = N._+_ n (pow 2 n)
```

Both `ag2o run --nat 0,2,10 power.agda` and the executable from
`ag2o build --nat -o power power.agda` on `0,2,10` print 1, 6 and 1034.
The call can pass through other functions. For example, keep `pow`
and replace the definition of `main`, including its signature, with

```agda
powerOfTwo : N.Nat → N.Nat
powerOfTwo = pow 2

main : N.Nat → N.Nat
main n = N._+_ n (powerOfTwo n)
```

This produces the same three results. The entry can use the original
input, earlier arithmetic results and the helper's answer together.
It can also call an earlier nonrecursive function with that answer.
If the loop exhausts its budget or overflows, execution skips the
remaining expression and rejects the batch.

### Combining recursive calls

A single entry can use up to eight recursive helper applications.
The helpers can differ, and one result can be an argument to the next.
For example, keep `pow` and change the last clause to

```agda
main n = N._+_ (pow 2 n) (pow 3 n)
```

The same JIT and AOT commands on `0,2,10` now print 2, 13 and 60073.
The two calls consume a total of `2 * n` steps when both powers fit.
All loops together have 4,096 steps per input. At zero remaining steps,
the next loop can return its base case. If it needs another step, both
commands exit with status 3 and discard the batch.

### Choosing a recursive call

The entry and its inlined helpers can choose a recursive call by
pattern matching. For example, replace the definition of `main` in
the power example with

```agda
main : N.Nat → N.Nat
main N.zero = pow 2 3
main (N.suc k) = pow 3 k
```

For inputs 0, 1 and 3 the results are 8, 1 and 9. Only the selected
arm spends steps or reports overflow. A split can use the result of
an earlier loop. Both arms count toward the eight calls and 256 visits
allowed at compilation.

### Computing a recursive initial value

A primitive recursion can start with a value computed by an earlier
recursive helper. Save the following as `seed.agda`.

```agda
module seed where
import Agda.Builtin.Nat as N

sum : N.Nat → N.Nat
sum N.zero = 0
sum (N.suc k) = N._+_ (N.suc k) (sum k)

main : N.Nat → N.Nat
main N.zero = sum 3
main (N.suc k) = N.suc (main k)
```

```sh
ag2o run --nat 0,5,4093 seed.agda
ag2o build --nat -o seed seed.agda
./seed 0,5,4093
```

Both runs print 6, 11 and 4099. The initial sum uses three steps once
per input. The remaining 4,093 steps suffice for the last input.
At 4094 the batch exits with status 3 and prints no results.
[Initial value checks and measurements](../../../.x/bench/history/2026_12_14_recursive_seeds/README.md)

### Calling a helper on each iteration

Keep `sum` from `seed.agda` and change the two clauses of `main`.

```agda
main N.zero = 0
main (N.suc n) = N._+_ (sum n) (N.suc (main n))
```

Each step calls `sum` on the current predecessor. The inner loop
spends `n` steps and the outer loop spends one more. For input 90
the loops take 4,095 steps in total and return 121575.

```sh
ag2o run --nat 0,1,10,90 seed.agda
ag2o build --nat -o nested seed.agda
./nested 0,1,10,90
```

Both runs print 0, 1, 175 and 121575. Input 91 needs 4,186 steps.
The batch exits with status 3 and prints no results. The same limit
applies to a recursive call in the arguments of a tail call.
The eight-call limit counts sites in the expanded program, so
running the same inner loop on every iteration costs one site.

[Nested loop checks and measurements](../../../.x/bench/history/2026_12_14_nested_loops/README.md)

[Branch measurements](../../../.x/bench/history/2026_12_14_guarded_calls/README.md)

[Budget proof](nat_jit.agda) · [Two-loop measurements](../../../.x/bench/history/2026_12_14_shared_fuel/README.md)

[Exit model](nat_jit.agda) · [Measurements](../../../.x/bench/history/2026_12_14_loop_result/README.md) · [Calling through helpers](../../../.x/bench/history/2026_12_14_loop_wrappers/README.md)

### Lowering from the erased IR

The [erased front end](nat_erased.mli) builds the same plan from the
lifted [erased IR](../../erase/erase.mli) that the JavaScript and Wasm
backends use ([decision 1354](../../../.x/decisions/1354_native_erased_front_end.md)).
It replaced the front end that read checked HIR, after emitting
byte-identical objects for every recorded program. The command line uses it
for `--nat` in `run`, `build`, `build object` and `dump clif`. A library
caller passes `Nat_erased.front_end` to `Nat_jit.prepare` for execution or
`Lower_unary.object_file` for a host object.

It inlines straight code, flattens records into words, allocates data
cells in the arena and turns each definition whose body contains `Again`
into a tail loop, including loops in a branch, in sequence and inside
another loop's body. A primitive recursion on a natural parameter becomes the one-seed fold of
[Primitive recursion](#primitive-recursion), with its other parameters
[fixed](#fixed-parameters) or [advancing](#advancing-parameters) by a fixed
stride, or the fold with [two preceding answers](#two-preceding-answers). A selector such as
`if_then_else_` evaluates its condition and both branches in the order it
takes them, as a strict call does, so an overflow in the discarded branch
still rejects the input. Closures, strings, characters, floats, machine
words, foreign code, lazy records and any other recursion are refused by
name.

```agda
count : N.Nat → N.Nat → N.Nat
count acc N.zero = acc
count acc (N.suc n) = count (N._+_ acc 2) n

main : N.Nat → N.Nat
main x = N.suc (count 0 x)
```

```sh
ag2o run --nat 0,3,4096 count.agda
```

This prints 1, 7 and 8193. Input 4097 exhausts the shared step budget.
Until the HIR front end was removed, the backend and command tests ran
every program through both front ends and compared every result, error
and object.

[Representation and selection model](nat_erased.agda)

## Generating code during checking

The [checker modes](../../semantics/core/README.md#evaluator-modes) and
[EvalJIT experiments](../eval/README.md) implement operations
of the type checker. Their results stay inside the evaluator.

## Scalar checks

The AOT comparison still covers 10,080 closed Nat and 3,250 closed Bool
entries. The executable tests also compare known, symbolic and prepared
results at each Boolean index. The [Agda model](runtime_jit.agda) proves specialization preserves the result
at each Boolean index in the model.
