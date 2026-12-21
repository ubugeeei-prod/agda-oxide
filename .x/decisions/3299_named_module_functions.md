# 3299. Retain named functions when specializing a module

A named function supplied to a fully applied module can be retained
in specialized member signatures. Require a completed global, closed
literal or solved variable application for each argument, and at least
one completed name. Check the surrounding binders and keep the usual
readback when arguments could escape. Can the result family of an
unused projection avoid computing its input too? See the
[measurements](../bench/history/2026_12_21_named_module_functions/README.md).
