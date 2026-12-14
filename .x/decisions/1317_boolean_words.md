# Represent Booleans as words in natural functions

The [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) handles one data
type, the builtin natural numbers. Programs that test a natural, such as
`pick (n < 10) (n * n) (n + 1)`, need Booleans as well. The roadmap asks
for a runtime representation before general data. Booleans are the
smallest step: two constructors without fields.

## Representation

Inside a natural function, a value of the checked builtin `Bool`
(`Scalar.boolean_layout`) is the word 0 for `false` and 1 for `true`.
The existing split already selects its first arm on 0 and its second on
any other word, so a Boolean split reuses it without a predecessor.
Booleans need no range check. A word of either type passes through loop
state and helper arguments unchanged.

- `false` and `true` lower to the literals 0 and 1.
- The checked `NATEQUALS` and `NATLESS` builtins, `_==_` and `_<_`, lower
  to an equality test and an unsigned less-than test. Naturals are below
  2⁶², so unsigned order is natural order.
- A helper may take explicit `Bool` arguments and return a `Bool`, beside
  natural and irrelevant arguments. A closed `Bool` definition is a
  constant.
- A split on a Boolean argument selects one of its two arms. As for
  natural splits, both native arms run branch-free and only the
  selected arm's value and failure reach the result.

Type checking already separates the two kinds of word, so no tag is
stored. The JIT and AOT share this lowering.

## Entry and command output

The first increment keeps the `Nat → Nat` entry. `ag2o run --nat` and
`ag2o build --nat` print naturals as before, and `agx_entry_nat` keeps
its result encoding.

A later increment can admit a `Nat → Bool` entry. `ag2o run --nat` and
the linked executable would print `false` or `true` on each line, as the
closed Boolean entry already does. The object ABI would return 0 or 1,
with −1 for an invalid input or overflow and −2 for exhaustion. That
increment changes the command-line driver and needs its own tests.

## Scope

Splits on Booleans inside a primitive recursion step and in the seed of
a fold, Booleans as the recursion position and other data types remain
unsupported. A Boolean recursive result in a tail loop is a word like
any other.

## Evidence

[BooleanWords](../../agda-oxide/semantics/jit/runtime/nat_jit.agda) shows that a split and
a register merge on the word of a Boolean take the arm the source takes,
and that a Boolean word passes every range check. It assumes the word
comparison instructions. Agda 2.8.0 with safe double checking and all
four Ag2O evaluators checked 690 definitions.
[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) cover comparisons,
Boolean helpers and constants, a fold calling a Boolean helper and a
tail loop carrying a Boolean, in both evaluators. A
[command test](../../agda-oxide/bin/agx_test.ml) compares `ag2o run`, a
linked executable and a C host, including overflow in an unselected
argument. The [measurements](../bench/history/2026_12_14_boolean_words/README.md)
compare a natural-flag encoding of the same program.
