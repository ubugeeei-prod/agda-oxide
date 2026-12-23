# Byte scanning

`Scan.scalar` and `Scan.swar` find the first occurrence of a byte in a
half-open range and return the range end on a miss. Both are checked with
OxCaml's non-allocation analysis. SWAR loads eight bytes as a 64-bit word and
uses a zero-lane mask to skip groups without a candidate. Exact scalar
refinement resolves candidate words and the tail. It is endian independent and
reads only within validated ranges. It is not a hardware SIMD implementation.

`Scan.printable_ascii` returns the first position in a range that is outside
printable ASCII or equals either of two delimiter bytes. It tests eight bytes
per word in the same way and finishes the tail one byte at a time. The string
literal renderer uses it to copy printable runs.

`Scan.contains` tests whether a byte string occurs in another. It compares the
fragment only at the occurrences of its first byte, which `Scan.swar` finds.

`scan.agda` characterizes the scalar search: the result never leaves the text,
bytes without the needle are passed over, a miss reports the length, and the
first occurrence is reported exactly. It then proves that skipping whole blocks
cleared by any test that has no false negatives returns what the scalar search
returns, for every way of cutting the text into blocks. That is the argument
for eight lanes in a word and would be the same for sixteen in a vector
register. For the zero-lane mask it models each word as byte lanes with a
borrow passed between lanes and proves that the lowest lane equal to the
needle is always marked, so the mask has no false negatives
(`word-test-sound`, `word-find`). For the printable test it models the carry
into each lane's high bit (`mark-ascii`, `mark-non-ascii`). That 64-bit
subtraction, `lnot`, and the high-bit mask act lane by lane as modelled is not
proved. For `Scan.contains` it proves that every occurrence is found and that a
position with another first byte can be skipped (`occurs-found`, `occurs-skip`).
Exhaustive target-byte/lane/range tests and randomized differential
cases compare the SWAR implementation to the scalar implementation, including
high bytes and NUL.

There is deliberately no automatic architecture dispatch or speed claim yet.
Representative benchmarks must justify selecting SWAR over scalar. Future SIMD
backends must retain this same oracle and pass target-specific validation.
