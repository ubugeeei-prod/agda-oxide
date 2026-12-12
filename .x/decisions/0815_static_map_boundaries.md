# Exercise static map budgets and retries through lookups

The [placement model](0398_static_map_serial_marks.md) explains serial
marks within a search. Check the probe budget and the transition between
seeds with [native tests](../../lib/static_map/static_map_test.ml).
Assert the resulting values, misses and build errors. Keep the placement
arrays and seed private.

## Inputs

Use 32,768 distinct keys of 32 bytes each. They simultaneously reach
the key count and 1 MiB limits. Extending one key by one byte must fail
the aggregate budget. Changing the input array after a successful build
must leave the original table intact.

Two keys share the only bucket in a two-key table. One probe cannot
establish distinct placements for both keys. Also check a negative
probe limit on the map entrypoint and a duplicate in the final sorted
pair before placement begins.

For each table size, a local probe tried consecutive decimal suffixes
on `k` starting at zero until placement needed a second seed. These
three short sequences exercise different resets with the current hash.

| Keys | State that changes on retry |
| --- | --- |
| `k4234` through `k4235` | The same bucket receives both keys again. Its chain must start empty. |
| `k1751` through `k1756` | A bucket holding a single key becomes empty. Its size must reset. |
| `k1081` through `k1092` | Seven slots were already occupied when the first seed failed. They must be available again. |

The tests read every mapping and check the neighboring nonmembers. If
the hash changes, repeat the probe to check that these inputs still
reach the retry path.

## Evidence

Run the same command at `26dcda41` and with only the test changes.

```sh
./x mutate lib/static_map/static_map.ml lib/static_map/static_map_test.ml
```

| Suite | Sites | Detected | Survived | Timed out | Excluded |
| --- | ---: | ---: | ---: | ---: | ---: |
| [Original](../bench/history/2026_12_12_static_map_tests/before.txt) | 165 | 123 | 41 | 1 | 0 |
| [Extended](../bench/history/2026_12_12_static_map_tests/after.txt) | 165 | 135 | 29 | 1 | 0 |

Nine additional detections concern limits or duplicate detection. The
other three skip clearing the bucket heads, sizes or slots. All 14 native
cases passed. The timeout remains separate from detected mutations.

## Choice of target

The [Nat128 rerun](../bench/history/2026_12_12_static_map_tests/nat128.txt)
reproduced all five survivors from [the earlier measurement](../bench/history/2026_12_12_branch_coverage_7753ec97/nat128_mutations.txt).
Two skip a leading zero byte on machine integer conversions. A changed
initial accumulator shifts out after 16 bytes. Both invalid digit
sentinels exceed every valid digit, and subtracting equal values still
returns zero. The public result values cannot distinguish these changes.
Avoid testing physical identity of the zero representation.
