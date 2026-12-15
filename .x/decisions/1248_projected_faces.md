# Select the active partial element before quoting its projection

The [projected relation comparison](1240_projected_relations.md)
still visits many freshly built arguments. In Woset, a short history
of sixteen inspected pairs of dependent sums finds both physical
identities in only 1,818 of 1,278,473 comparisons. Inspecting where
the relation is constructed points back to face substitution in Glue
conversion. See the [counts and experiments](../bench/history/2026_12_14_projected_faces/README.md).

These reductions use checked terms, an ordinary face assignment and
the existing conversion state. They belong in shared evaluation in all
four modes. The distinction follows the owner's *Dependent JIT Language
Specification v0.1*, sections 9.4, 14.7 and 22. Neither rule creates
a runtime specialization, retains a new cross-check artifact or depends
on a target architecture.

## Narrow the readback

For a singleton assignment, recognize the exact function
`λ o → (system (erased o)).field` where the first capture is a
saturated, visible, registered `primPOr` with the given interval kit.
Require unique inference, a stable opening and the existing long
conversion threshold. The existing face selector charges a step when
the left face is the mapped variable or its complement. A true left
face chooses the left branch, a false left face the right branch.
A decision about the right face alone is insufficient.

Keep the binder and both projection identifiers. Pass the same canonical
erased evidence as ordinary primitive reduction. Merely reusing the
wrapper leaves an extra application when the branch stays neutral.
Read back the projected function, then evaluate that syntax with the
original face substitution. The chosen branch may itself depend on
the coordinate. Restricting just the captured environment also
multiplied subsequent work in the trial. It remains unclear which
sharing established by readback accounts for that difference.

[FaceClauses.project-φ1 and project-φ0](../../agda-oxide/semantics/core/eval/eval.agda)
prove the corresponding pointwise observation laws in the partial
element model. They assume evidence at that point. Executable tests
check the recognizer, canonical evidence on neutral functions, both
fields and polarities, scope and inference guards, charging and depth
exhaustion. The model does not establish refinement of the evaluator.

## Compare the surrounding datatype application

During inspection of a common datatype head, use the existing
relation test on the last argument. Require equal-length prefixes
of at most eight arguments. Each pair must consist of equal rigid
levels, either bare or with one matching projection including its
name. These arguments have no solving or replay effects. Keep the
outer step and depth check and any replay requested earlier. On a
miss, use the original spine comparison, including evidence handling.
The bound caps speculative work regardless of external arity.

Cheaper walks can put repeated lambda inspections below the old
256-step admission threshold. Admit a successfully completed body
after 192 steps. Keep the initial 4,096-step delay, probe backoff,
table capacity, solver and depth guards, and inspection lifetime.
[Tests](../../agda-oxide/semantics/core/unify/unify_test.ml) exercise the
prefix bound, field and level mismatches, unsolved arguments, evidence
replay, and reuse of a 255-node body with a changed-capture control.
The short-body test exhausts its step budget in a control build with
the threshold set back to 256.

## Evidence and next question

At the same later Woset assignment, steps fall by 20.8%, cumulative
allocation by 15.4% and median CPU time by 11.0%. Live data stays
flat. The smaller completed checks use 10,008 additional bytes in
total and the same number of steps. The full file still exhausts
650 million steps. In the integrated profile the last 3,309 sampled
ticks have the same origin and solved count. Standalone substitution
there builds 1,311,050 changed closures at a cost of 72,196,596
steps. How many changed environment slots can the bodies actually
reach, and what would it cost to establish that at construction time?
