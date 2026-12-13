# Reuse discharged equations inside a single retry pass

After [sparse solution sharing](1186_sparse_solutions.md), Woset
still compares the same values at the same level several times.
Small intervening equations separate some otherwise identical calls.
Remembering only the immediately preceding equation missed them.

Keep up to eight successful comparisons that cost at least 4,096 steps.
Allocate the array on the first qualifying return. Use the ordered
operand identities, level, source origin, inversion depth and argument
depth. Always run the existing guard and path checks first. Exclude
guarded retries, rewriting and operand capture. Leave the separate
trial wake operation alone.

A return qualifies only if the solution and meta counts and the
physical pending list are unchanged. Check every intervening return,
even a cheap one. In this sequential loop a committed assignment
increments the solution count. A speculative rollback restores the
original cells, meta frontier and queue. A nested pass owns its own
array. No result can enter from a different trial with equal counters.
Reset the valid prefix on each change, postponement or guard. Start
every pass empty. Charge one step on each hit. A mismatch still returns
the original offending equation and exhaustion propagates.

This distinction between waking, proving and reusing follows sections
9.3–9.4 of the owner's *Dependent JIT Language Specification v0.1*.
The current optimization uses ordinary evaluator state. It does not
compile a specialized evaluator or change the trusted evaluation mode
of section 14.7. The `QuietRetries` lemma in `unify.agda` proves
removal of a repeated semantic transition across state-preserving
steps. Identifying these transitions and enforcing the work budget
remain implementation obligations covered by tests.

The [measurements](../bench/history/2026_12_14_completed_retries/README.md)
include the missed adjacent-only opportunity, the cost on completed
roots and a new profile past the assignment. The remaining question
is which transport bounds can be carried forward across openings
without retaining the whole dependent environment.
