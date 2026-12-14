# Resolve a constructor operator behind an invalid pattern head

In [Names-below](https://github.com/graded-type-theory/graded-type-theory/blob/fbe73619ae020bee2ca5caabf97903d1eef5df7d/Definition/Untyped/Names-below.agda#L235),
`supᵘ` is the constructor of a predicate. It also spells the middle of
the term constructor `_supᵘ_`. In `{t = _ supᵘ _}`, treating the middle
name as an ordinary argument would apply a wildcard. Agda 2.8.0
parses this as an infix constructor pattern.

Pass the original atoms of a raw pattern to its head check. If the
name-first parse tries to apply a wildcard or an identifier that is
neither a constructor nor a pattern synonym, use the existing bounded
constructor grammar once more. Require exactly one alternative and an
operator at its root. Leave sections disabled. Check its operands and
constructor normally. Already parsed subtrees carry no raw sequence
to reinterpret. A valid constructor head continues down its original
path without a second scope lookup.

No retry follows an argument, type or coverage error. Qualified
delimiters remain local to this sequence. The existing four-name
limit on alternatives applies and parser exhaustion remains a resource
error. A clause with five dual occurrences of `op` in the reduced
case stops at that bound.

[Measurements and controls](../bench/history/2026_12_15_pattern_operator/README.md)
cover the accepted wildcard and variable heads, invalid operands,
repeated variables, dot patterns and mismatched results. The
constructor-headed `z op y` control is still rejected for missing
coverage where Agda reports an ambiguous parse. Deciding ambiguity
between two otherwise valid constructor applications remains open.
