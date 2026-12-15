# Keep generalized variables bound during nested instance search

A signature can require a class instance for a compound type such as
`List (List A)`. Once generalization freezes `A`, a candidate for
`C ℕ` cannot provide `C A`. The initial search knew this, but the
recursive search for the chosen candidate's premises lost that
information. It retained candidates waiting on the bound variable
and reported ambiguity.

Carry the bound status through candidate trials with backtracking
and through committed obligations, including retries. A committed
child can run immediately. Check the child's goal first since a
candidate can introduce fresh variables. Keep waiting candidates
when a nested goal still has an unfrozen metavariable.

Agda 2.8.0 and agx accept one and two list layers with a local
instance. They also accept two with backtracking. Both reject a
missing instance, an instance over a different variable and two
competing local instances. The
[tests](../../agda-oxide/semantics/elab/constraints/instances_test.ml) cover
the nested case and all three rejections.

With the library flags, the checker retains all 71 agda2hs successes
after [0802](0802_record_parameter_visibility.md) and accepts the
four Monoid and four Semigroup modules. The
[optional Agda recheck](../bench/history/2026_12_12_branch_coverage_7753ec97/README.md#agda2hs)
rejects some of these sources. Haskell.Law.Eq.Instances now reaches
the triple equality at line 131. See the
[control](../bench/README.md#nested-generalized-instances).
