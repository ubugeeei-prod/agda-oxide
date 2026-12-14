# Compile the EvalJIT application templates in native tests

[Operand environments](1353_operand_type.md) changed the types read by
variable lookups and stored by application eliminations. The generated
OxCaml still mixed those cells with the values returned by evaluation.
The original 75 cases passed because they exercised the interpreter,
examined source or supplied code by hand. Compiling emitted expressions
against the new core rejected six of eight cases.

Read variables with the evaluator's cell reader, keep intermediate
arguments as values and construct operands at the neutral spine. Keep
the four arguments to a transport as values. Neither the order of
evaluation nor the lifetime of the freshly bound environment changes.

A Dune rule runs the test generator and compiles its single functions
and shared table. Four fixtures cross neutral and transport actions with
variables and residual closures. On the original emitter the rule fails
to type-check the mixed neutral. With the fix the tests compare each
function and the interpreter with the ordinary full-slice evaluation on
two environments, including zero fuel and a full depth budget. They
also reject a stale solution. These are executable comparisons, not a
refinement proof. Revisit the cell reader if operands gain suspensions.
The checker still has no dependency on this compiler.
