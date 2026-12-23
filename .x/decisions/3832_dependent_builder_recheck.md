# Recheck record arguments in the store produced by the trial

A call trial may assign variables shared by multiple inputs. Some
positions do not participate in inference. Comparing the inputs that
happened to participate would leave a gap in a congruence argument.

Extend the [dependent telescope](3825_wrapped_builder_congruence.md)
with a [result family](../../agda-oxide/semantics/core/unify/unify_projected_calls.agda)
indexed by the arguments. Compare both spines under one assignment.
The dependent pairs of arguments and results are then equal, and any
observation of those pairs agrees. The premise requires a fresh match
of every input. A mismatch leaves the image comparison necessary.

Agda 2.8.0 accepted the safe specification with double checking. All
four release modes at 982f6e84a checked 23 definitions. Trial rollback,
bounded inspection and detecting requests to solve again remain
implementation obligations.
