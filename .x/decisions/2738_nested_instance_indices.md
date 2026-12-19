# 2738. Nested indices in cubical instance trials

An outer candidate parameter cannot stand for a type containing
the index of a family under comparison. Follow the [direct
index test](2671_abstract_family_index.md) through relevant type
parameters of defined data and record types and through function
types. In cubical trials, a variable in a closed data index still
matters for conversion when erased. Skip irrelevant arguments,
record indices with possible eta, projections, rewriting and operand
capture. Charge the walk and stop looking after 64 steps. A missed
occurrence leaves the candidate to ordinary comparison.

When matching the family itself makes a single outstanding comparison
of rigid variables reflexive, replay that comparison for a candidate
allowed to overlap other instances. Require an unchanged assignment
and meta count during replay. Extending replay to an overridable
product also accepted a constant family for which Agda still reports
ambiguity, so the test keeps both constant and irrelevant indices
as negative cases.

Agda 2.8.0 and the release agree with both inferred and explicit
carriers and reject both ambiguous cases. The original Bishop.Weak
example now determines the path on cardinalities. Its inductive
method remains open. See the
[control](../bench/history/2026_12_19_nested_instance_indices/README.md).
