# Check local solutions before expanding nested record proofs

PointwiseTensor applies the strong braiding near line 662. A solution for
a symmetric monoidal functor contains both a record and a builder call.
Repeated readbacks of this pair each spent about 9.57 million steps looking
for pending dependencies. The release checker at 1630a0d70 exhausted
the default budget there.

For a two-field constructor with a populated constructor followed by an
applied, completed global call, try the store argument in
[3827](3827_settled_store_segments.md). Require unique call inference,
retained calls and the ordinary file guards, including no solution trial
or opaque block. Charge a tick for every inspected local slot, require
each to be solved and check the completed prefix with its current kept
parameters. Use the existing limits of 16,384 locals and 2^20 prefix
slots. This reuses the prefix invalidation rules and caches no new facts.
An inconclusive check leaves the dependency scan in place. Solution
conformance and field adoption still run.

The regression failed before the change. In all four evaluators it checks
new and retracted solutions, a withheld parameter, an opaque block and a
trial. The full incremental check passed 804 specifications and 9,013
native tests. The release reference process finished 1,803 definitions
under the original budget. Check the importing SymmetricMonoidalFunctors
separately before counting it.

See the [control measurements](../bench/history/2026_12_24_settled_nested_records/README.md).
