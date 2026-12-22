# Keep the original module annotation for getContext

Decisions 3629, 3631 and 3633 used the closed signature for the module
prefix. Closing can unfold an alias. A macro matching a hidden function
returning Alias saw Family instead, accepting the wrong branch. An
inferred local declaration can also lack a suitable signature entirely.

Retain a scoped closure per individual module annotation or inferred
parameter, even before reflection is imported. Use its checked syntax
only at the original level with rigid prefixes and a convertible type.
A later split may rebuild the environment spine. Read back solved holes
through the macro quotation path and keep the ordinary fallback for
unsupported syntax. Restrict signature recovery to direct clause goals
without module parameters again. Shared annotations still need separate
investigation.

Agda 2.8.0 and all four evaluator modes accepted the alias and rejected
the unfolded name both directly and under an inferred local declaration.
Equality's Parametrised/Tests checked 280 definitions in all four modes
and Propositional checked 236 in reference mode. List/All/Recursive now
passes line 557 and stops during reduction at 643:80. No coverage credit.
The workspace check passed 8,819 tests and 476 safe specifications.

See the [control measurements](../bench/history/2026_12_23_written_parameter_domains/README.md).
