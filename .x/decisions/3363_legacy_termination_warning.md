# 3363. Warn on the legacy termination pragma

Follow Agda 2.8.0's nicePragma in Agda.Syntax.Concrete.Definitions
for the exact NO_TERMINATION_CHECK spelling. Emit the existing
PragmaNoTerminationCheck warning and enter the same sealed
signature path as NON_TERMINATING. Keep the safety check, the
top-level signature and group constraints and the warning policy.
Never treat this as a claim that a definition terminates.

Can diagnostics for a pending group distinguish its members more
precisely without widening the accepted scope? See the
[measurements](../bench/history/2026_12_21_legacy_termination_warning/README.md).
