# Chain complexes and univalence for rings

Four [additional inputs](additions.txt) increase the lower bound from
[857](../2026_12_16_sum_equivalence/checked.txt) to
[861 of 1,257](checked.txt) (68.50%) across builds. Each input passed
Agda 2.8.0 with `--no-default-libraries` in a separate checkout. The
[hashes](sources.sha256) refer to the unmodified inputs from Cubical
f92da774dd687f717fd0db4e095768e1b73c7a8f.

The [16 fresh process runs](integration.tsv) used the pinned release
compiler with `check --jobs 1 --include . --diagnostics compact` and
each evaluation mode. No command overrode the step limit. Each mode
reported 123 definitions for OrderedCommRing.Univalence on 89dea23af.
The remaining runs used d6624a1a2 with the
[successor split change](../../../decisions/2286_successor_fields.md)
later published in 7220a894c. ChainComplex.Base has 42 definitions,
ChainComplex.Finite has 32 and CommRing.Univalence has 149.

The [per-module budget](../../../decisions/2284_per_module_step_budget.md)
on the second build allows CommRing.Univalence to finish at the default
limit. The [earlier run](../2026_12_16_macro_heads/README.md) needed a
larger diagnostic allowance. This changes how imported work is charged.
The timings include concurrent work and do not establish a speedup.
Ring.Properties still exhausts its own budget.
