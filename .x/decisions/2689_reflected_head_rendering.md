# Format an unapplied reflected name in the active scope

Cubical Mini uses `formatErrorParts` to name helpers and recover a
constructor's mixfix spelling. An approximate diagnostic is unsafe
here because the returned string affects generated code. Accept a
single term part containing a bare constructor or definition with no
operands. Check the head kind and demand that its short spelling
identifies the same entity in scope without a local shadow. Reject
other forms. The diagnostic and debug printers remain separate.

Agda 2.8.0 and the release checker produce `_,_` for the pair
constructor and `example` for a local definition. A different expected
string fails, and a supplied operand remains unsupported. Metaprogram,
quotation and elaboration tests passed. The [release checks](../bench/history/2026_12_19_cubical_mini_derived_show/README.md)
exercise the generated instances and identify two remaining recursive
instances whose termination is unresolved.
