# 2294. Carry the current scope into interaction probes

The editor and proof search changes met in 7f8c71bba. Both branches
checking a parenthesized probe still built the old Session.goal record,
so the release build failed before it could run any checks.

Supply the same scope as an ordinary goal, alongside the current context
and the expected or inferred type. The probe still runs only after the
inner expression checks. Ordinary parenthesized expressions are unchanged.

The release checker built and 167 named prover and LSP cases passed,
including interaction, command, goal and fill tests.
