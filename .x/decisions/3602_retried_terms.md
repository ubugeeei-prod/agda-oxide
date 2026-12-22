# Retry terms that are not sections without a section's wait

`cong (λ x → ε · (x · ε)) (·Comm _ _)` stopped in Cubical's
`CommMonoid/GrothendieckGroup` at 99:69. Two instances fit `·Comm`, so the
proof is postponed until its type names the carrier. The retry then applied
the wait of an [operator section](2584_pair_sections.md) to every postponed
name or application. That rule asks for a known argument type, which a proof
of a path never has.

Ask for it on retry only when the term parses as a section. The other terms
keep the rules that postponed them. A build without this rule on retry was
the only one of four variants that checked the file.

Agda 2.8.0 accepts the program in the tests. The small test has two
candidate instances and rejects a term that is not a path.
