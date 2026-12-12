# Prune inaccessible arguments under rigid postulates

At `e191a10f`, `Data.Map.Prop` failed at line 225 on `elem key (keys m)`.
The goal `Foldable T` could use the list instance or a candidate for
`Map K`. The equation for the second operand required `T k` to be
`List k`. While testing the map candidate, the fresh metavariable for
`K` could mention variables outside the remaining scope of `T`. This
left the comparison stuck before it could detect the conflicting heads.

Use the existing scope restriction under a postulate with no active
rewrite rules, as under a datatype. The postulated head cannot reduce
away an argument. This generalizes the special case for PathP from
[decision 0679](0679_groupoid_laws.md). A rule can discard an argument
when its pattern matches, so retain the conservative behavior for a
postulate with rules.

Agda 2.8.0 and agx agree on the reduced list and map calls, including
the two different results proved by reflexivity. Two competing list
instances still make the list call ambiguous. With a rule identifying
`Map Bool A` and `List A`, both checkers keep the map candidate and
report ambiguity for the inferred family. With the family supplied
explicitly as `test {List} key items`, Agda reports ambiguity while
both the baseline and revised agx accept. The separate comparison
of partially applied heads with rewrite rules remains open.

Both normal and double-checked Agda accepted the pinned Containers
import closure. agx now checks all four affected files from the
[previous corpus](../bench/history/2026_12_12_branch_coverage_7753ec97/agda2hs/agda2hs.json).
Data.Map.Prop reports 84 definitions, Test.Agda2Hs.Data.Map six,
and Data.Map and Containers zero each.
See the [paired control](../bench/history/2026_12_12_rigid_postulate_arguments/README.md).
