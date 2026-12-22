# Retry a record after its section universe settles

The use of `ap (_×ₒ 𝟚ₒ)` in the proof about excluded middle in
`Ordinals/Exponentiation/Taboos.lagda` left a universe applied to an entire
ordinal product. After the ordinary call comparison failed, the checker
expanded the product proofs during both a speculative check and retries.
This exhausted the step budget before the section could settle.

Keep the original equation when a solved alias exposes that shape in
lossy mode. Require the same completed record builder, matching prefixes
and final call heads, a common rigid universe, and an open section applied
to a result of that builder in the alias context. The queue belongs to the
surrounding trial. Neither a field nor a level is inferred from injectivity.
Keep the existing restrictions on the other two join cases.

The regression checks both orientations in all four evaluators. The
original operands survive an early retry, an equal level discharges the
constraint and a conflicting one fails. A reference trace on the pinned
file now reaches the later index check for `f (inr ⋆)` in `X`. That check
still exhausts the budget. No entry is added to package coverage.

See the [control measurements](../bench/history/2026_12_22_section_record_retries/README.md).
