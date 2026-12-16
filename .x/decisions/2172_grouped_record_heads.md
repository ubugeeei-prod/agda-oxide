# Match grouped clause heads before record fields

The [Kitcat proof of codependent extraction](https://github.com/biocini/kitcat/blob/c8711ce5d28b88a74db32c11a3bb7d1d7b35dc37/src/Bb/CatsWithExplicitInterchange/Gist/CodepExtractAgree.lagda.md#L131-L142)
gives `_·ʰ_` the clause `(F ·ʰ g) γ = F (sub g γ)`. Its three
arguments are variables. The extra parentheses group the first two
operands with the operator. Treating the entire group as an argument
pattern rejected the definition before checking its body.

In the restricted part of a record, match a grouped prefix name against
the preceding signature. For an infix head require exactly three atoms
and a single unqualified operator part. Read the signature with
`Mixfix.notation` and require one part with holes on both sides. The
standard clause checker handles resolution and elaboration after this
shape check.

Apply the same variable check to the enclosed operands and every
trailing argument. Keep constructors and pattern synonyms out of the
restricted prefix. Inspect one group only. Each enclosed argument is
visited at most once, and operator analysis is needed only for a
potential infix head. More general mixfix groups remain open.

[Agda, Ag2O and equivalent-output checks](../bench/history/2026_12_16_grouped_record_heads/README.md)
