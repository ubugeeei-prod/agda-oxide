# 2908. Infer a list from a complete neutral pair call

The result of splitting a nonempty list is a pair whose first field
can be mapped by an alias of a pair eliminator. Recognize the fixed
pair constructor after a saturated split on a single eta record.

Use the same-head argument comparison of Agda's
`Agda.TypeChecking.Injectivity.useInjectivity` only when the other
application is rigid, both calls are saturated and every clause
produces the same checked pair constructor. Require an observable
first field of ordinary data type with multiple constructors. Leave
rewriting, capture, sealed heads and projected calls to the existing
rules. An eta record with irrelevant fields need not reveal any
argument.

Agda 2.8.0 with double checking and Ag2O both infer the list in the
whole pair example. Both reject the wrong list and leave inference
from just the first projection unresolved. Lint and 1,395 named cases
passed. Which constraint prevents inferring the witness in Discrete? See the
[measurements](../bench/history/2026_12_21_neutral_pair_calls/README.md).
