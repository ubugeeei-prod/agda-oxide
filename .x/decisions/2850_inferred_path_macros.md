# Keep inferred proof relations in ordinary operand checking

At `e8f54f444`, the instance composition case in `head_instances_test`
started reporting withheld reflection on a valid proof. The goal was a
relation metavariable. After instance search it reduced to a path with
two unknown endpoints. Waiting for the right endpoint before running
the left proof macro deprived the application of a constraint.

Skip the [substitution delay](2848_substitution_endpoint.md) when the
incoming head is a flexible relation. Ordinary checking can run the
proof in its original context. Still force other heads to expose a path.
Requiring an already visible PathP broke the upstream quotient example.

The instance case and the substitution case pass, including their
negative controls. Agda 2.8.0 with double checking accepts the proof
of the true endpoint and rejects the false one. The 152 metaprogram
cases passed. All four modes still check the 84 definitions of
`Cubical/Algebra/CommAlgebra/Quotient/Base.agda` at upstream
`f92da774dd687f717fd0db4e095768e1b73c7a8f`. This adds no pinned credit.

See the [control measurements](../bench/history/2026_12_20_inferred_path_macros/README.md).
