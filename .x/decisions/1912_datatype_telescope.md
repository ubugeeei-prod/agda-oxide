# Infer dependencies in datatype headers

Graded Type Theory declares a variable of type Cons _ _ and uses
it with a term of a given length in a datatype parameter. The length
of the context must agree with the length of the term. Binding every
variable before checking the parameter types left both holes open.

Reuse the [record telescope inference](0506_generalize_record_telescopes.md)
for fully annotated datatype parameters that mention variables with
compound domains. Keep simple names on the direct path. The signature
following the colon still introduces indices separately.

In an index such as ∀ y → Identity y → Set the hidden parameter of
Identity can depend on a constructor's target. Reuse the deferred
header range when the index telescope has open goals. A shared scan
with record fields skips solved and frozen metas. Closing the data
declaration still requires all goals and index sort checks to succeed.

Agda 2.8.0 and all four evaluator modes accept both reduced views and
reject inconsistent indices, capture of a later binder, a missing
constraint and a conflicting second constructor. The original
Definition/LogicalRelation.agda advances from 57:14 through 1093:9 to
a local module application at 1094:14. This does not count that root.

See [paired measurements](../bench/history/2026_12_15_datatype_telescope/README.md)
for the cost of inferring every parameter list and the narrower choice.
