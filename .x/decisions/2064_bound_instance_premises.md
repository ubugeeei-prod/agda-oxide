# Settle instance premises while their carriers are bound

The argument `x ∷ xs` in stdlib-classes' `Test.Measurable` can name
a list constructor or a nonempty list constructor. Instance search for
its measure considers a measure of lists and a local measure of the
bound element type. A bound type parameter cannot be the datatype of
the written constructor.

Reject the rigid carrier in the existing constructor trial, including
a frozen metavariable that stands for a generalized type parameter.
After selecting the list instance, retry the dependent constructor
and the instance premises while the generalized variables are still
bound. Checking the constructor can determine the type of the list
elements, which in turn determines the premise's instance.

Ordinary pinned Agda 2.8.0 agrees on the original and the reduced
acceptance and rejection cases. Its strict check accepts the reduced
explicit-carrier proof. With a generalized carrier, the strict check
of the reduced case reports `ConstructorDoesNotTargetGivenType` at
the list constructor. The
[replay and measurements](../bench/history/2026_12_15_bound_instance_premises/README.md)
record these checks separately.
