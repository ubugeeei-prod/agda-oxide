# Retain record methods and instance field visibility

Keep instance methods in their declaration block instead of flattening
the record body. Only an instance constructor is a constructor directive.
Copy overlap pragmas with instances on module application. Otherwise the
fallback and a closer variable can incorrectly become ambiguous.
At 155:23 of Graded/Usage.agda, the With-omega method was missing.
Retaining the method alone reached an ambiguity at 157:9.

In a field block, the instance keyword registers a projection. The
signature's double braces independently request instance search when
constructing a record. Preserve both, as required at 65:7 in
Graded/Usage/Decidable/Assumptions.agda. Ordinary hidden fields in such
a block remain unsupported. The tests distinguish opening the projection,
constructing with a candidate, missing candidates and ambiguity.

Agda 2.8.0 accepted Usage and the assumptions module. For the method
change five reduced controls compared against --double-check included
two successes, ambiguity, a missing candidate and an invalid pragma
before the last field. All four modes checked 1,053 definitions in
Usage. In reference, cached, native and projection order the user times
were 2.07, 2.00, 2.00 and 2.01 s, with peak RSS of 405700608, 404357120,
406978560 and 405536768 bytes.

## Same-output cost

Use the [reference command](../bench/history/2026_12_15_substitution_conversion/README.md#original-sources)
with Configuration-types/Instance/Configuration.agda under /usr/bin/time -lp.
The pinned compiler produced identical output for 125 definitions.
In the isolated method change, user seconds were 2.32, 2.43, 2.40, 2.33
in before/after/after/before order. Instructions in billions were
17.419, 17.438, 17.436, 17.419, about 0.1% more for retaining methods.

The separate field visibility change gave the following results.
Mean instructions increased by about 0.06%, with no clear change in time.

| Build | User s | RSS bytes | Instructions |
| --- | ---: | ---: | ---: |
| b521272c | 2.01 | 393314304 | 17415312183 |
| Field visibility | 1.99 | 390529024 | 17435377962 |
| Field visibility | 1.96 | 390905856 | 17431333683 |
| b521272c | 1.94 | 393297920 | 17428843560 |
