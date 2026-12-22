# Compare neutral values of singleton records under postulated families

A user reported that `P (f x)` and `P x` differ for a postulated `P` over a
record without fields, or with only irrelevant fields. Agda accepts both.

[Typed comparison](0881_singleton_neutrals.md) already had the eta rule, but
two conditions kept it from running. The types of a postulate's arguments,
and the results of function types, were consulted only when `IsOne` was
loaded. These paths were added for partial elements. The rule also listed
pairs of heads one at a time, so two distinct postulated calls were missing.

Consult the domains of every postulated family and walk every function type
after ordinary comparison fails. At a singleton record, accept any two
neutral values: a variable in scope, a definition or a call stuck on a
variable. This is upstream's `compareTerm` at `isSingletonRecord`. Calls
waiting for a metavariable stay on the retry path.

Agda 2.8.0 accepts the positive cases of `expression_conversion_test.ml` and
the companion module `SingletonNeutrals`. Records with a relevant natural
number, or without eta, are rejected.
