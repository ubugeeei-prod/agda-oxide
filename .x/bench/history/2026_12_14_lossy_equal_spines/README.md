# Equal spines under lossy unification

[Unifier](../../../../agda-oxide/semantics/core/unify/unify.ml) · [Decision](../../../decisions/1343_grouppath_lossy_profile.md)

`Cubical.Algebra.Group.GroupPath` enables `--lossy-unification`. A
debug build printed the steps of every `Session.unify` call above one
million steps, and of every lossy comparison and trial above 20,000 and
200,000 steps. The first-order comparison of two retained calls
(`Unify.lossy_compare`) compared their spines in a trial and then compared
the two evaluated images in inspection mode. Calls of
`Cubical.Algebra.Group.GroupPath.uaGroup` with the same arguments and
identical value hashes on both sides cost 568,000–672,000 steps each, almost
all in the image comparison. They occurred six times in
`uaCompGroupEquiv` and inside the larger comparisons of `cong`, `_∙_`
and `_≡_` around them.

The equations of `uaCompGroupEquiv` (lines 153–158 at f92da774). Both
debug builds were made from `c0a3039f`, one with the change and one without:

| Position | Source | Steps before | Steps after |
| --- | --- | ---: | ---: |
| 153:24 | `caracGroup≡ _ _ (` | 6,511,588 | 1,197,869 |
| 154:3 | `cong ⟨_⟩ (uaGroup (compGroupEquiv f g))` | 9,495,327 | 9,495,315 |
| 155:12 | `uaCompEquiv _ _` | 4,640,686 | 4,333,438 |
| 156:3 | `cong ⟨_⟩ (uaGroup f) ∙ …` | 7,112,658 | 7,112,668 |
| 157:12 | `sym (cong-∙ ⟨_⟩ …)` | 7,112,473 | 7,112,473 |
| 157:17 | `cong-∙ ⟨_⟩ (uaGroup f) (uaGroup g)` | 9,446,482 | 7,113,373 |
| 158:3 | `cong ⟨_⟩ (uaGroup f ∙ uaGroup g)` | 4,693,352 | 4,693,362 |
| total | | 49,012,566 | 41,058,498 |

The whole clause compilation of `uaCompGroupEquiv` took 47,664,397 steps
after the change. The other equations compare spines that need solutions,
so they keep the image check. Removing the image check in every case, as
Agda does, lowered the full-file instruction count by 7.2% (175.6 G). The
default budget was still exhausted, so that variant was not adopted.

## Whole-file effect

Release builds, one job, compact diagnostics, run one after the other on a
loaded machine. The baseline is `ab21947c` and the candidate is `c0a3039f`
with the change. The two commits differ only in records outside the
evaluator and unifier:

| Build | Result | Instructions | Peak footprint (MB) |
| --- | --- | ---: | ---: |
| baseline | budget exhausted | 189,199,123,221 | 1,515.4 |
| candidate | budget exhausted | 185,213,633,813 | 1,501.9 |

With `--max-steps 1000000000` the candidate gets past `uaCompGroupEquiv`
and the declarations up to `PropTrunc→Group-coh-coh`. It then spends more
than seven minutes of CPU in `PropTrunc→Group`. A 20-second sample of that
phase is dominated by evaluation rather than unification: `project`,
`apply`, `quote_elims`, `read_back`, `transport` and `variable_bound`.
GroupPath therefore still blocks its importers, and this change does not
make any of the 409 dependent modules check. The blocked set was not
rerun, because each of those modules fails when it checks `GroupPath`.

## Differential

`c0a3039f` against the same commit with the change. The sample was the 29
Cubical modules that enable `--lossy-unification` without importing
`GroupPath`, every sixth module that passed in the
[demanded operands differential](../2026_12_14_demanded_operands/README.md),
`Int.Properties` and `AbGroup.Base`. That gave 58 modules. 57 finished
before the run was stopped. `Cubical.Data.IterativeSets.Pi` ran for more
than five minutes of CPU with both builds and did not finish.

| Result | Modules |
| --- | ---: |
| Checked by both, same first line | 48 |
| Failed in both, same first line | 8 |
| Changed | 1 |

The changed module is `Cubical.Data.IterativeSets.Sum`. The baseline
exhausted the budget after 133.5 G instructions. The candidate stopped
after 33.1 G with `56:19: typing: unsolved metavariable: this implicit
argument cannot be inferred` at `E .fst = El⁰ x ⊎ El⁰ y`. With budgets
of 300,000,000 and 1,000,000,000 steps, the baseline reports the same
diagnostic after 195,195,998,423 and 195,196,771,550 instructions. The
candidate reaches the existing failure sooner, and the outcome is the
same.

A debug baseline then printed every lossy comparison whose spines fitted
without an assignment but whose images did not fit. It printed nothing
for the 29 modules above, apart from `IterativeSets.Pi`, or for
`GroupPath` at the default budget. Over the 48 checked modules the
candidate retired 0.78% fewer instructions.
