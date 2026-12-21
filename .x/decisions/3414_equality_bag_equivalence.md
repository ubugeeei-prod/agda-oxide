# 3414. Check Bag-equivalence in Equality

The module previously ran out of steps during erasure checks.
With [bounded sharing](3413_shared_erasure_scopes.md) the checker
now completes the original file and its imports in reference, cached,
native and projection modes. Count the file once. Dependent modules
require their own checks. See the
[measurements](../bench/history/2026_12_21_equality_bag_equivalence/README.md).
