# Prove natural's machine-integer and word conversions exact

[`natural.mli`](../../lib/natural/natural.mli) documents `of_int`,
`to_int`, which is `None` exactly above `max_int`, and `of_word` and
`low_word`. [`natural.ml`](../../lib/natural/natural.ml) implements them
with byte loops and a guard. Records
[`1312`](1312_natural_canonical_and_add.md) through
[`1319`](1319_natural_long_division.md) covered the arithmetic.

## Model and proofs

* `bytes-of`, `of-int`: c bytes from the least significant, each
  `rest land 255` before `rest lsr 8`, then trim. `bytes-of-value`: every n
  below `k^c` is written exactly. `of-int-value`, `of-int-bytes`: `of_int`
  reads back every n below 2^64, `max_int` included.
* `guard-read`, `to-int`: refuse more than 8 bytes, then read from the most
  significant with `n lsl 8 lor byte`. A prefix that already exceeds the
  guard `max_int lsr 8` is refused. `guard-read-exact`: the result is
  exactly the value up to `limit g = g · k + (k - 1)`, and nothing above
  it. A prefix within the guard cannot overflow. `to-int-exact`: the
  length check refuses nothing readable, because a canonical value of more
  than 8 bytes is at least `k^8`. `guard-limit`, `limit-below-word`,
  `to-int-bytes`: on 64-bit hosts the guard's limit is `max_int` itself.
* `halves`, `halves-value`: `of_word` writes 4 bytes of each half, the low
  half least significant, and its value is `low + 2^32 · high`.
* `halves-of`, `halves-split`: `low_word` reads the 4 bytes of each half.
  The shifted bytes do not overlap, so `lor` is their sum. The halves and
  the bytes above them recompose the value, so `low_word` is the value
  modulo 2^64.
* `unique-at`, `halves-round-trip`, `word-round-trip`: `low_word (of_word
  ~high ~low) = (high, low)` for halves below 2^32.

## A resource limit in ag2o

The word proofs are stated for a variable byte count c and instantiated
at 4 only through definitions. Agda 2.8.0 checks
`of-word-value : … → value (of-word high′ low′) ≡ low′ + pow 4 * high′`
proved by `halves-value 4`. ag2o stopped on it with `checking resource
budget exhausted`, even with `--max-steps 400000000`. This repro, appended
to `module Base` of `natural.agda` at this commit, stops ag2o the same way:

```agda
  pow-four : ∀ h → pow 4 * h ≡ pow 4 * h
  pow-four h = refl
```

The same lemma in a file containing only `k = suc (suc b)` and `pow`
checks in under a second. The trigger therefore depends on the
surrounding file, and the message covers step exhaustion, stack overflow
and memory alike.

The evaluated division from [`1319`](1319_natural_long_division.md)
remains the other repro. Appended at the end of `natural.agda`, it took
76–125 s per ag2o mode:

```agda
divides-across-byte :
  Bytes.div-mod (0 ∷ 1 ∷ []) (3 ∷ []) ≡ just (Bytes.division (85 ∷ []) (1 ∷ []))
divides-across-byte = refl
```

## Evidence

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (574 definitions) in 10–13 s per
mode. ag2o rejected two mutations: a guard one larger, and halves written
in the wrong order. A new case in `natural_test.ml` round-trips `of_int`
and `to_int` at 0, 255, 256, around 2^54, and up to `max_int`. It refuses
`max_int + 1` and a 9-byte value, round-trips four boundary word pairs,
and reads the low 64 bits of a 96-bit value.
