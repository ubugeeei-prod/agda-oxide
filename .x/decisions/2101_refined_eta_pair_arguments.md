# Retain the surviving fields of a refined eta pair in metavariable arguments

A nested equality refinement can turn a context slot into
`(p .fst , (p .fst , p .snd .snd))`. The fresh metavariable shortcut
classified the nested constructor as computed and retained only
`p .fst`. A later implicit argument could no longer be solved to a
projection of `p .snd .snd`.

Keep that reconstructed eta pair as one argument. Pattern inversion
maps its two surviving projection prefixes to the corresponding
fields of the parameter. Reads of the copied first field use the
outer first field. The rule checks both constructor and projection
identities and refuses overlap with another argument. Once an inverse
prefix is found, the ordinary renamer reads any later eliminations
through it.

The executable regression infers an implicit argument from a
surviving projection three fields deep and checks its reduction law.
Pinned Agda 2.8.0 with `--double-check` agrees. The colocated proof
specifies the two projection identities on the reconstructed pair.

On the pinned GTT inputs, `Unary.agda` advances to `657:40` in all four
evaluators. `Quotient.agda` resolves the implicit argument at `306:16`
and reports its remaining `wfRecBuilder` equality at `292:42`. That
equation was already pending in the earlier declaration trace.

[Paired process timings](../bench/history/2026_12_15_refined_eta_arguments/README.md)
