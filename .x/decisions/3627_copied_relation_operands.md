# Recover fixed arguments of a copied relation operand

A projection can return a relation applied to a marker from a different
module. Reducing that relation exposes the marker's original name and
fixed arguments. Follow unsealed copies only when the stored body
applies the registered predecessor and its definition number decreases.
Keep field copies on the separate projection path. Recover syntax through
the macro argument reader and eta-contract the expanded application.

Without contraction one forwarding lambda still appeared as a lambda
and two nested forwarders made the operand unavailable. Agda 2.8.0 with
double checking and four release modes now agree on the original name,
one and two openings, the index of the fixed variable and a distinction
between addition and a literal. A copy name, a missing marker and an
incompatible proof all fail. The focused suites and 8,814 native tests
passed with 476 safe specifications.

In a diagnostic run Equality's parametrised suite passed the marker
search and reached `compute-args′` at 52:13. The carrier of the proof
is still pending when the macro asks for its function type. How can
the binder be inspected without guessing that carrier? No file is
credited. The propositional module still checks 236 definitions.

See the [control measurements](../bench/history/2026_12_23_copied_relation_operands/README.md).
