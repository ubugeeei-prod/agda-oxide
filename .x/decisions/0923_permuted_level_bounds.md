# Recognize reciprocal level bounds after generalization

At line 161 of `Data.Container.Indexed.Combinator`, the response
level of the constant container remains implicit. The inverse proof
constrains its maximum with the payload level to equal each of them.
Generalization inserts the level variables before the written arguments
of the signature. The metavariable still takes its arguments in their
original order, so the [ordered check](0854_local_level_bounds.md)
missed this application.

Keep the linear walk for arguments already in descending slot order.
On the first inversion, check the entire spine for distinct in-scope
bare variables including the compared level. The fallback scans tails
for duplicates, uses constant extra space and charges every comparison
to the checker budget. Its worst-case cost is quadratic in the arity.
The two equations must still use the very same argument sequence.
Keep the 32-equation search limit and exclude guarded constraints.
Ordinary assignment determines which parameter supplies the solution.

The `PermutedLevels` proof in `unify.agda` checks inference and reduction
under Agda 2.8.0 with `--safe --double-check` and under agx. Both
checkers accept either order of the two constraints and reject either
bound alone or a strictly greater level. Native tests also check a
different permutation in the second bound, repeated variables, a
missing argument, a non-variable, a guarded equation and exhaustion
during duplicate detection.

At standard library revision `2a5a0dec0` the baseline stopped in the
same signature for both roots. `Data.Container.Indexed.Combinator`
now checks 68 definitions and `Data.Container.Indexed.FreeMonad`
checks 66.

[Paired generalized level checks](../bench/history/2026_12_13_permuted_level_bounds/README.md)
