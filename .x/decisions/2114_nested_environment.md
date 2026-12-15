# Check the proof before specializing a nested environment

TypeTopology's System T embedding transports equality with
`ap (λ f xs x → f (xs ‚ x)) (preservation t α)`. The extended environment
itself accepts a hidden type argument. While the domain of `f` was open,
elaboration inserted that argument and specialized the environment.
The later equality proof requires a function on the whole environment.

Use the existing constrained operand path when the first untyped
explicit binder of a multi-binder lambda heads an application to one
parenthesized application. The check already requires a flexible input
domain and later arguments. It retains a typed placeholder until those
arguments and the application result have supplied constraints. The
ordinary lambda checker then checks the operand and the unifier equates
it with the placeholder. Arguments keep their written order.

The [colocated proof](../../agda-oxide/semantics/elab/expressions/head_operands.agda)
shows that the transported reflexivity proof computes to reflexivity.
Pinned Agda 2.8.0 with `--double-check` and all four Ag2O modes check
the proof and agree on six isolated cases. They accept the direct
application and an inferred second argument. They reject an incorrect
endpoint, a changed second argument, an unconstrained first argument
and an indeterminate hidden index. The native heads suite passes 83
cases and the erasure and irrelevance differential checks.

[Replay and control](../bench/history/2026_12_16_nested_environment/README.md)
document twelve checked files and one pre-existing diagnostic difference
on `rank`. Whether the same delay helps a lambda that applies its first
binder to several arguments remains open.
