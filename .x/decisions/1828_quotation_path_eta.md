# Recognize path eta through the four-argument view

The lambda case in `Quotation_context.eta_contract` needs the final
interval variable and the path immediately before it. Match these two
applications directly. The remaining prefix must apply `PATHAPPLY`
to a level, a family and two endpoints, as in
`Session.path_application`. Use [the local four-argument view](1617_four_argument_view.md).
A short prefix fails and an extra argument leaves an application where
the rule requires a definition. No argument list is built.

Keep the session and the path mode in a local recursive worker. Look up
the builtin only in path mode and after matching the exact global call.
The lookup can affect interface reuse. Keep the occurrence check on
the path and the ordinary eta rule with its projection guard in order.

A standalone comparison of the guards with a counting builtin lookup
agreed on 3,744 combinations of head, arity, binder usage, final argument,
path mode and builtin binding. The generated projection test exercises
[the replay of an inferred path](0692_generated_paths_and_square_eta.md).
Disabling path contraction made both this example and Cubical's
`flipSquareEquiv` fail with a withheld term. Upstream Agda 2.8.0 and
all four processor modes accept the example and reject its altered
codomain. The quotation suite passes 20 cases. Metaprogramming keeps
its 61 cases and the differential run over 3,000 generated inputs.

[Measurements](../bench/history/2026_12_15_quotation_path_eta/README.md)
