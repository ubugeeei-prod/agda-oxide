# Expose the computed domain of a composition split

The [split change](../../../decisions/2829_split_domain.md) takes the six-definition example from a boundary
error on acb477ad0 to success in all four release modes. Agda 2.8.0 and
each mode reject the independent loop substitution. PinSn still fails at
271. No new file is counted.

[Fresh checks](controls.tsv) of Cubical/HITs/S1/Base.agda at f92da774d
with release reference and one job all checked 86 definitions. A is
acb477ad0 and B includes the split change. Mean user time was 2.4375
and 2.3325 seconds, peak RSS 321994752 and 322355200 bytes. The last A
run was slower than the others. This is a control, with no speed claim.
