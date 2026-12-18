# Infer a motive from a distinct projected field

A substitution in T.Strict needs a result computed by one field
of a record while the endpoint is another projection. In
`?m Γ r (r.x) = r.y args` the distinct field y must come from r.
After ordinary inversion fails, require a single final projection
and a unique direct slot for the same receiver in the prefix.
Read the spine from that slot, marking the receiver repeated while
renaming every argument. This retains the occurs and scope checks.

The direct test covers distinct and identical fields and ambiguous
uses of the receiver in the arguments. Agda 2.8.0 with double checking
and the release checker accept the reduced independent call and
reject a different index. The previous checker left the valid hole
unsolved. A call using the receiver again in an argument remains
outside this rule, even if another equation could disambiguate it.

Renaming, unification, elaboration and interval differential tests
passed. T.Strict checks 144 definitions. The concurrent control's
mean user time rose 4.2% with a change below 0.1% in instructions.

See the [control measurements](../bench/history/2026_12_18_distinct_field_motives/README.md).
