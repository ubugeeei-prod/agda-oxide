# Generated call graphs decide termination as pinned Agda does

The termination checker's cases are written by hand. A wrong acceptance
admits a non-terminating definition, so this record adds a seeded
differential test against pinned Agda 2.8.0.

## What is tested

The "termination differential" cases in
[`termination_test.ml`](../../agda-oxide/semantics/elab/datatypes/termination_test.ml)
generate 1,500 modules from seed 1 with a linear congruential generator in
the test. Each module defines one to three functions `f0…` over `ℕ`, with
one or two arguments, either in a `mutual` block or after forward
signatures. Each function splits its arguments by one of five covering
shapes: a variable; `zero` and `suc x`; `zero`, `suc zero`, and
`suc (suc x)`; a split on the second argument; and a nested split on both.
Each right-hand side is built from pattern variables, `zero`, `suc`, `_+_`,
and calls to any function of the block, nested calls included. Call
arguments are mostly pattern variables, so that both decreasing and
non-decreasing call graphs are common.

The test pins Agda's verdict for every case (accepted, or "Termination
checking failed"; no case fails for any other reason), the MD5 digest of
the generated sources, and the indices where agx currently disagrees.
`AGX_TERMINATION_DUMP`, `AGX_TERMINATION_SEED`, and
`AGX_TERMINATION_COUNT` write the cases as files for the oracle.

## Findings

410 cases are accepted by both and 1,024 rejected by both.

- **agx accepts, Agda rejects** (2 cases, T189 and T715). The smallest is
  `f (suc zero) y = f y zero`. Agda does not count the closed argument
  `zero` (or `0`) as below the pattern `suc zero`, although it accepts
  `f (suc (suc zero)) y = f y (suc zero)`. `zero` is a proper subterm of
  `suc zero` and the function terminates, so this is a parity divergence.
  The unsound neighbours `f (suc zero) y = f y (suc zero)`, which loops at
  `f 1 1`, and `h 1 = h 2; h 2 = h 1` are rejected by both.
- **agx rejects, Agda accepts** (64 cases). Most are calls whose
  constructor arguments select a clause that does not call back, such as
  `f1 zero = f1 (suc zero); f1 (suc x) = x`, or
  `f0 x zero = f0 zero (suc x); f0 x (suc y) = y`.

The termination lane owns both classes and shrinks the lists in the test.

## Scope

This is executable conformance evidence on generated inputs over `ℕ` only:
no other data types, no higher-order or record arguments, no `with`, and
no sized types. It is neither a specification proof nor a refinement
proof; the size-change model in `termination.agda` is unchanged.
