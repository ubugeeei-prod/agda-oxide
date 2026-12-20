# 2933. Reconstruct checked constructor parameters for tactics

A tactic can ask checkType to reconstruct a constructor applied to
unknowns. Check the constructor against the actual type, keep its
written parameters and verify them by conversion. Inspect at most
two transparent alias steps. Normalizing a parameter such as 1 + 1
would change what the tactic observes. Keep nested constructors that
need reconstruction, irrelevant fields and unavailable syntax out of
this path. Record fresh field metas at their typed binder spines.
Require an exact context match when replaying them.

Resolve callback instances only for a fresh macro queue outside
trials, captures and rewriting. The original final hole checks remain.
A wrong equality endpoint and a tactic expecting the reduced parameter
both fail. All five Agda specifications passed double checking and the
release checker. Lint and 1,445 focused cases passed.

How much of the same reconstruction can safely run inside a discarded
speculative branch? See the
[measurements](../bench/history/2026_12_21_reconstructed_constructors/README.md).
