# Read module parameters in their own context prefix

A module parameter's type can refer to earlier parameters and bind
additional variables of its own. Read that domain from the owner's
signature at the prefix that ends immediately before its slot.
Require the registered module parameter count, direct clause slots,
the original environment, conversion with the initial goal and
conversion of the domain itself. Keep speculative and rewriting
contexts out. Leave ordinary argument inference unchanged.

Agda 2.8.0 with double checking and all four release modes agree
on the index of the outer variable under a hidden binder, and
reject the index shifted by a later parameter. The same dependent
product in a clause argument still needs separate support.

The release checker gets through the first two examples in Equality's
parametrised suite. At 58:15 the marker is inside an application of
a variable. Which names should be exposed there? The propositional
module still checks 236 definitions. No new file is credited.
The native check passed 8,816 tests and 476 safe specifications.

See the [control measurements](../bench/history/2026_12_23_module_parameter_domains/README.md).
