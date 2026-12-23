# Preserve module parameters when a record method comes first

A partially applied module can export a record module with
both fields and methods. Whichever member comes first can
supply the telescope for a later open. In
Locales.LawsonLocale.SharpElementsCoincideWithSpectralPoints
the method point sorts before the field point-fn. In the
[small case](../../agda-oxide/semantics/elab/declarations/applied_sections_test.ml)
alias precedes get. The callable type hides B. Using that type
for the opening rejected an explicit Nat but accepted an omitted
B and even a hidden {Nat}.

Extend the [projection rule](1410_record_module_visibility.md)
to direct nested members with a record receiver after the
remaining parent parameters. Follow the declared number of
parameters to an explicit receiver with a record head. Charge
each step and keep the ordinary path for other forms. The
section type gets the parent binder visibility. The callable
type, the record's own parameters and the receiver are unchanged.
Re-exports do not qualify.

In separate source checks Agda 2.8.0 with `--double-check`
and the four release modes agreed on all eleven inputs.
With a method and a field, Nat r and _ r passed. Bool r, r and
{Nat} r failed. Without fields Nat r passed and r failed.
Adding a record parameter C instantiated at Bool accepted
Nat r and Nat {Bool} r, rejecting {Nat} r and Nat {Nat} r.
The native suites passed 60 applied module cases, 102 declaration
cases and three differential cases.

The incremental check passed 8,845 native tests and 481 safe
specifications before the concurrent builtin refactoring. The
release recheck on 89b2b0846 passed the same focused suites and
all eleven examples in all four modes. The controls isolate
the visibility change before that integration. Equality's
Parametrised.Tests and Propositional passed with 280 and 236
definitions, respectively.

The opening at line 565 of SharpElementsCoincideWithSpectralPoints
failed in a diagnostic build with compact solution readback. With
the method fix and compact readback, a probe reached the step
limit at line 662. With only the method fix, the reference run
was stopped by an external memory guard at a sample of 2,148,896
KiB. Can we keep the solved applications folded while computing
which arguments the definition uses? No package credit here.

See the [control measurements](../bench/history/2026_12_23_record_method_visibility/README.md).
