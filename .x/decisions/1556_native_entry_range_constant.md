# Share the natural range limit between native blocks

Seven tail calls can each carry two 28-field records, a natural, and a
Boolean. The JIT ran this program, but the AOT object exceeded the native
shape budget. The input guard emitted its own maximum natural constant
and every compilation block emitted a copy.

Define the range limit once in the function's entry block. It dominates
each use, including the object input guard and the arithmetic range
checks. The JIT and AOT now need the same number of builder values for
their initial failure flags. The bridge retains its command, value, and
loop limits.

Pinned Agda verifies the expected naturals by reflexivity. The portable
plan, JIT, and AOT object pass the wide-branch regression. The linked
executable and JIT accept input 585 and reject the batch containing 586
with exit status 3 and no output. The C entry still returns −1 for inputs
outside the host natural range.

The [emission comparison](../bench/history/2026_12_15_native_range_constant/README.md)
records the object dump and its range constants on the adjacent
27-field control.
