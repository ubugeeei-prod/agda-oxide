# Infer an outer path under a later binder

Comparing families under a function type can leave a path equation
`?p i = q i` where the fresh argument comes after `i`. Requiring the
coordinate to be the last variable blocked
`Cubical.Categories.Presheaf.Properties`.

Allow one outer coordinate when the right side is an earlier variable,
a field on it, or an earlier path at exactly that coordinate. Traverse
trailing projections and plain earlier arguments with a work charge.
Retain both endpoint obligations and run ordinary scope checking on the
whole solution. A later argument such as `q i z` must not escape.

The focused expression and unification suites passed 89 and 201 cases.
Eleven small controls agreed with Agda 2.8.0 with double checking in
all four agx modes, including six accepted inputs, a wrong endpoint and
a later binder escaping. The original module passed all 166 definitions
on the isolated change. More general dependent spines remain open.
