# Check the run-time fields recovered by an index split

Use [source cases](../../agda-oxide/semantics/elab/constraints/indices_test.ml) to
observe the [quantity rules](0794_index_domains_and_forcing.md) through
the body of a clause. A successful split alone does not establish that
the right values are available when the clause computes.

- A nested list index exposes an erased field past two later binders.
  A closed equation checks that the function returns the third element.
- In `pair : @0 A → B → Pair A B`, the splitter must skip the two type
  parameters, leave the first component erased and recover the second.
  Reading the first component fails. Changing a successor index itself
  from run-time to erased also prevents recovery.
- Reversing the equality between an erased and a run-time variable
  must preserve the run-time variable.
- A record containing a number and a flag can agree with a one-field
  record on the number. The flag remains independent. Selecting the
  wrong field type prevents the valid refinement.

Agda 2.8.0 with `--no-libraries --double-check` agreed on the outcomes.
With one record erased, Agda reports `UnusableAtModality` for the goal
that mentions it. agx rejects the split earlier at the field equation.

## Mutation evidence

Run the following on `e191a10f` and again with only the test changes.

```sh
./x mutate agda-oxide/semantics/elab/indices.ml agda-oxide/semantics/elab/indices_test.ml
```

The first result matches the [7753ec97 report](../bench/history/2026_12_12_branch_coverage_7753ec97/index_mutations.txt)
byte for byte. Both runs exercised all 362 sites with no exclusions or
timeouts.

| Suite | Detected | Survived |
| --- | ---: | ---: |
| Original | 243 | 119 |
| [Extended](../bench/history/2026_12_12_index_splitting_tests/index_mutations.txt) | 257 | 105 |

Of the 14 newly detected changes, three affect projection refinement
and eleven affect the recovery of fresh fields. All 55 named cases
passed natively.

## Open compatibility question

Agda accepts the following under `--erasure` with the standard natural
numbers renamed to `ℕ`. It also accepts the same record with
`no-eta-equality`. At this revision agx rejects both because recovery
stops at record constructors. Establish when a record field is available
at run time before extending recovery across that boundary.

```agda
record R : Set where
  constructor r
  field fst : ℕ
data D : R → Set where
  c : (@0 n : ℕ) → D (r n)
pick : (x : R) → D x → ℕ
pick x (c n) = n
```
