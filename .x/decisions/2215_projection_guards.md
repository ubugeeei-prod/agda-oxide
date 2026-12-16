# Reuse two slot indices for repeated projection heads

Retain two integers in the [projection history](2193_projection_inputs.md).
A guarded execution promotes the current slot before entering the
projection. On a later visit, check the entry now occupying each slot.
A prepared entry with the same immutable source identifies both the
global number and the slot that decoding would have selected. Read the
field tree, evaluation mode, solution bodies and operand readiness
again. Neither the two indices nor a solved counter authorize execution.

On the [600M Simulation prefix](../bench/history/2026_12_16_projection_guards/README.md)
the latest and previous slots avoided 9,148,320 and 1,204,656 decodes.
No plan saw the same environment as on its preceding hit. Caching those
environments would keep parts of the dependency graph alive for no
observed benefit. A separate probe for declined plans displaced more
successful lookups than it recovered. Combining the readiness walk
with operand selection reduced cell visits but barely moved whole-run
instruction counts. Leave both experiments in the benchmark history.

In three fresh processes per arm the same binary used 0.17% fewer
instructions at 100M and 0.15% fewer at 600M. The long prefix allocated
450,368 extra bytes. Standalone builds differed in peak RSS on Hexagon
and the long prefix. That variation did not persist within the same
binary. The completed controls show no consistent improvement.

The route is constant work on a match. Live validation still takes time
linear in the widest slice, bounded by 32 slots. Pay for two probes on
a miss, one extra global number per prepared plan and a small wrapper
per history. Keep the existing Glue trigger and admission policy.
The installed evaluator and RuntimeJIT stay unchanged.

This follows the guard and lifetime constraints of the dependent JIT
language specification v0.1, sections 14.5–14.7 and 22.4. The
[Agda model](../../agda-oxide/jit/eval/projection_inputs.agda)
proves the same decoded target for any list of hints given a correctly
indexed table and a sound identity test. It assumes those invariants.
Native tests cover collisions, changing solutions and global withdrawal.
The private driver checks sampled executions against ordinary evaluation.

Could a future read-only evaluation scope expose a dependable lifetime
for solved code? Measure the cost of establishing such a scope and the
remaining validation work before adding another specialization.
