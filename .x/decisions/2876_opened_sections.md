# 2876. Check both sections of opened binary methods before path endpoints

In the proof that the Zariski lattice has its universal property,
delaying a section under cong lets endpoint constraints prune the
placeholder before the section supplies its captured receiver.
Checking only the trailing section clears line 299 but the leading
one fails at line 326.

For lossy inference, inspect at most 32 captured binders of an opened
operator. Two explicit parameters immediately after them suffice
to check the section in argument order. Retain the existing rules
for a global operator with no captured parameters, for hidden
parameters and for instance search. A section still has to check
against its domain and both endpoints still undergo conversion.

The signature of the induced homomorphism identity remains costly.
Can its operand ordering avoid expanding both lattices? See the
[measurements](../bench/history/2026_12_20_opened_sections/README.md).
