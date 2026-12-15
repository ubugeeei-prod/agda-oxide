# Substitute projection arguments from resolved contexts

A where clause can delay checking local types. In that case, permit
projection substitution only at the original clause depth with shadowing
off. Verify each resolved argument is an in-scope variable. A record body
may additionally supply a projection path starting at the last binder.
Reject the shortcut for a path containing applications. Quote only the
path and keep earlier guards against rewriting, operand capture and
defined slots. Unsolved receivers still take the normal checking path.

The 21-definition nested record control needs 17,121 steps before
the changes, 8,941 with clause variables and 760 with both changes
(SHA-256 prefixes 206704c3da9c, ecc728f25b5b and ecaed57f6b55).
The deep case and correctly indexed projections pass Agda 2.8.0
--double-check. A wrong level or projection and an unconstrained
receiver still fail. The applied module and record suites include
37 and 36 named cases with one differential check each.

See [the three original modules](../bench/history/2026_12_15_projection_paths/README.md).
