# Resolve an action's type before entering its continuation

In agda-prelude's Tactic.Nat.Auto, the last statement formats a
dependent error message. A previous overloaded bind left a variable
of unknown type in the local context. Instance search must consider
the fields of that variable. This held up the string instance and
prevented the format from revealing the next function argument.

When the continuation of a named bind has a flexible or blocked
domain and both equations and instances are pending, retry them
before binding the variable. Defer any still-open obligations to
their ordinary checks. Candidate collection and ambiguity handling
stay unchanged.

A reduced example with two indexed bind instances reproduces the
failure. Agda 2.8.0 and Ag2O accept it. The native cases also check
that a wrong argument and a hole fail. See the
[control measurements](../bench/history/2026_12_17_do_instances/README.md).
