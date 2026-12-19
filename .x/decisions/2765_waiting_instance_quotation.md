# 2765. Resume quotation of an instance after an explicit block

An omitted binder tactic can inspect quoteTC of an earlier instance.
Agda 2.8.0 exposes a meta at that point. Resolving the instance
unconditionally would make a tactic succeed even if its meta branch
raises an error. Instead look through at most eight initial binds.
Probe the continuation with an opaque argument list and require an
immediate blockOnMeta on the quoted meta itself. No TC effect has
run at this point. Skip the probe inside trials and operand capture.

Resolve that instance and keep other pending instances aside while
settling its new obligations. Reconstruct the witness over rigid slots
using saved terms for nested instances. Reading back the entire
witness lost the hidden lambda binders in Extensional-Π. Use normal
quotation restrictions on solved arguments and check conversion
against the assigned witness before resuming the continuation. The
interpreter still checks the reflected evidence and the final goal.

The reduced binder tactic and upstream Agda agree on the right and
wrong instance names. Without an explicit wait Agda reports the
tactic error and Ag2O still refuses inspection of a withheld term.
Eleven native suites passed. The broader problem of replaying effects
before a block remains open. See the [package check](../bench/history/2026_12_19_cubical_mini_quotient_properties/README.md).
