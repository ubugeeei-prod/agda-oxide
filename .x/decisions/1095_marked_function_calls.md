# Scope inference pragmas to the defining module

Follow the per-function branch of Agda 2.8.0's `compareAs` alongside
[global lossy unification](1085_lossy_unification.md). Retain ordinary
conversion by default. When unique solutions are disabled, compare
arguments only for functions marked by `INJECTIVE_FOR_INFERENCE`.
Keep the global option independent of these marks.

Record a declaration-site mark in the module interface. A mark on an
imported name affects the current view but does not propagate through
a re-export. Track imported global ranges and charge for the ownership
lookup. Restore the caller's mode after checking a dependency.

Seventeen controls agreed with Agda, including explicit unique mode,
aliases, builtin functions, sibling imports and re-exports. Two more
feature cases now agree. A mark changes inference only. It provides
no proof of injectivity.
