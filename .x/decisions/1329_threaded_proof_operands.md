# Measure proofs that are threaded through calls but never inspected

[`1323_demanded_operands`](1323_demanded_operands.md) defers an operand
only for the duration of one call. This record measures the two cases
that were expected to need more: a division in the `natural` model and
`Cubical.Data.Nat.Root`. It also sets out the design that the second case
would need. Nothing in this record changes the evaluator.

## The division of 256 by 3 no longer needs anything further

[`1319_natural_long_division`](1319_natural_long_division.md) removed an
evaluated division of 256 by 3 that took 76–125 s per mode. The case was
reconstructed in a scratch module that imports `lib/natural/natural.agda`:

```agda
_ : div-mod (0 ∷ 1 ∷ []) (3 ∷ []) ≡ just (division (85 ∷ []) (1 ∷ []))
_ = refl
```

A module that only imports `natural` sets the cost of the import, so the
case costs the difference.

| Build | Import only | With the case | The case |
| --- | ---: | ---: | ---: |
| `caea863b` | 39.31 G | 157.99 G | 118.68 G |
| `caea863b` with demanded operands | 38.87 G | 48.44 G | 9.56 G |
| `ab21947c`, the change on main | 39.09 G | 48.44 G | 9.35 G |

Demanded operands alone cut the case by 12.4×, to about 0.8 s of user time
in the reference mode. The removed case could therefore return as an
evaluated test in that mode. The other three modes were not measured.

## Root needs proofs that outlive a call

`Root` checks `√2Digits 20`, the integer square root of 2·10⁴⁰. The module's
own comment reports a typechecking time of about 15 ms for that test in
Agda. Every ag2o build stops at once with
`checking resource budget exhausted`, after 2.2 s of user time that is
spent on imports. Budgets of 10⁹ and 10¹⁰ steps give the same result,
because the step budget is not what runs out. A debug build that names the
function whenever `run` comes within 40 levels of the depth limit
(20,000) shows the recursion:

1. All 40 frames are `Cubical.Data.Nat.Properties.+-zero`. The binary
   search calls `search[ 0 , n ] zero-≤ ¬P0`, and
   `zero-≤ {n} = n , +-zero n` evaluates the path field `+-zero n` by
   recursion on n = 2·10⁴⁰ + 1. The search only uses that field in a
   branch it does not take.
2. With that field made `abstract` in a scratch copy, all 40 frames are
   `Cubical.Data.Nat.Order.Inductive.≤ᵗ-refl`. Its source is the argument
   `≤ᵗ-refl Δ` in `helper a Δ Δ (≤ᵗ-refl Δ) ¬Pa Pn`. `helper` passes this
   argument to its own recursive calls and never splits on it.

Hiding `Σ<ⁿ`'s proof component, `≤ᵗf`, `sum≤gap/2+mid` and the search's
`P≤` did not reach a check either. Each of these proofs is linear in a
numeral of 40 to 80 decimal digits. Each is either a field of a constructor or an
argument passed down through recursive calls, and the decision is made
before the proof is reached. Demanded operands cannot defer them: the leaf
that receives such an argument reads it, if only to pass it on, so its
cell is forced when the leaf's environment is built.

## Design for proofs that outlive a call

A value that waits for its consumer has to survive in environments and in
constructor fields. The bounded form proposed here is an immutable
suspension `VSuspended of closure`, the operand term and its environment:

- **Creation.** Only a demand leaf creates one, for a deferred cell at a
  discardable position whose only reads are operand positions of
  applications. The plan records this read kind next to `reads`. A split,
  a head, a projection or a primitive argument still forces the cell.
  The fields of a constructor application in such an operand are
  suspended in the same way.
- **No memoization.** A suspension is evaluated afresh each time it is
  forced, as a closure body is. It reads the metavariable solutions that
  are current when it is forced. A rolled-back trial therefore cannot
  leave a stale value behind, and the value is immutable, so domains can
  share it.
- **Bounded repetition.** Every force charges steps, so the budget still
  bounds the total work. A suspension that is forced twice costs twice.
  This keeps the risk to programs that pass the same proof to more than
  one consumer that inspects it. The creation rule above admits only
  operands that the receiving leaf does not inspect.
- **Exhaustiveness.** A new value constructor breaks every exhaustive
  match, and the compiler lists those sites. A match with a `_ ->` arm,
  of which there are 364 in `eval.ml`, 354 in `unify.ml` and 1,510 in
  `elab`, would misclassify a suspension without any warning. The first step
  must therefore route every observation through `force`, which is the
  only place that evaluates a suspension. The current matches must be
  audited until no `_ ->` arm can receive a suspension. Quotation forces
  suspensions, so readback and diagnostics are unchanged.

This is a larger change than demanded operands. It is not attempted until
the `_ ->` audit has a mechanical check. One option is a phantom
type that separates forced values from possibly suspended ones at the
boundaries of `eval`, `unify` and `quote`.

## Open questions

- Whether the other three evaluation modes also check the division case
  quickly enough to restore it.
- Whether a lighter rule covers `Root`. Agda's own sharing shows that
  laziness is enough there. An upstream evaluation order that skips
  proof arguments of types that reduce to `⊤` would not cover the path
  field `+-zero n`.
