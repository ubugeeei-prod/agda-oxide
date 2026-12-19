# 2731. Explicit interval lambdas in reflected paths

Check an explicit reflected lambda at a known path type by introducing
the interval variable and checking the body in the family at that
variable. Use the same two endpoint checks as for written paths.
Retain ordinary function inference for a lambda with an open target.

Agda 2.8.0 and the release accept the constant path at true and
reject each of the two variants with a single false endpoint. See the
[control](../bench/history/2026_12_19_reflected_path_lambdas/README.md).
