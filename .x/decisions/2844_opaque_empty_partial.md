# Check an explicit empty partial element in an opaque signature

[Decision 2186](2186_path_lambda_boundaries.md) recorded a valid
signature that the checker still rejected. After the
[signature obligation change](2843_signature_pair_fields.md), the
absurd lambda over the empty face supplies the partial element of
`primSubOut` before the opaque signature freezes. The expression
test still expected the former limitation.

Agda 2.8.0 (3d04bac) with double checking, no libraries and the
test's safe erased cubical options accepts the original case.
It rejects a hole in place of the partial element, an unspecified
face, an unspecified right endpoint and a different extension.
The release checker on 4322fc114 agrees on all five verdicts.
Keep the explicit absurd lambda as an acceptance case and check
both a missing partial element and a mismatching extension.
