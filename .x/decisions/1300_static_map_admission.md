# Prove the admission checks of Static_map.build

[`static_map.agda`](../../lib/static_map/static_map.agda) proved that
placement keeps every member findable and that lookups verify keys exactly.
The checks `build` makes before placement were covered only by named cases.
They enforce the documented limits of
[`static_map.mli`](../../lib/static_map/static_map.mli): 32,768 keys,
4,096 bytes per key, 1 MiB in total, and no duplicate keys.

## Model the checks in the order build makes them

`Admission` takes the three limits as parameters. `lengths` is the
`Array.iter` pass in input order. It refuses a key longer than
`max_key_bytes`, then a key whose length exceeds what remains,
`max_total_bytes - total`. `repeated` is the scan over the sorted keys for
a key equal to its predecessor. `admit` checks the key count, then the
lengths, then duplicates. Keys appear through their lengths in input order
and their identities in sorted order. The sort itself is not modeled.

* `remaining`, `remaining⁻¹`: for a total within the limit, comparing with
  what remains is the same as comparing the new total with the limit.
* `lengths-admit`, `lengths-sound`: the length pass admits exactly the
  inputs whose keys each fit and whose total fits.
* `repeated-sound`: a reported duplicate occurs at least twice, sorted or
  not. `distinct-unrepeated`: distinct keys report none.
* `increasing`, `strict-distinct`, `sorted-unrepeated`: on sorted keys the
  adjacent scan is complete. When it reports nothing, the keys increase
  strictly and are distinct.
* `admit-complete`, `admit-sound`: `build` admits exactly the inputs within
  all three limits whose sorted keys are distinct.
* `longest-key`, `key-past-limit`, `full-total`, `past-total`: the
  documented limits, by evaluation with `Admission 32768 4096 1048576`.
  256 keys of 4,096 bytes fill the total, and one more byte is refused.

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (324 definitions). ag2o rejected
three mutations: `past-total` stated as admitted, a duplicate scan that
skips a pair, and a total check off by one byte. A new case in
`static_map_test.ml` checks the refusal order that `admit` models. The
count is checked before long keys, long keys before duplicates, and
within the length pass each key in input order.

These are specification proofs about a model and an executable conformance
case. They do not cover the sort, the probe budget or `Search_exhausted`,
and they do not show that the OCaml code refines the model.
