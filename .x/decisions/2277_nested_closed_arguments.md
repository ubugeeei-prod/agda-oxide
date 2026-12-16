# Let an argument begin with the delimiter its operator awaits

TypeTopology's `Locales/CompactRegular.lagda` writes
`∣ i , well-inside-implies-below F U (S [ i ]) ∣ W , c₁ , ι ∣ ∣` at line
733. The inner `∣ W , c₁ , ι ∣` is the last argument of an application
inside the outer `∣_∣`. The resolver stopped every application at the
part that the enclosing operator awaits, so the outer bar closed early
and the rest could not be read. Agda 2.8.0 accepts the line, and 31
unchecked TypeTopology modules import the file.

Keep the first parse unchanged. When it and the existing retry for
nested leading operators both fail, and some name part also begins an
operator without a leading hole, parse once more. In that pass an
application first tries such a part as the start of a closed operator
argument. If that operator cannot be completed, the part again closes
the enclosing operator. A sequence with a reading in the earlier passes
keeps it. Both retries share the original step budget.

The [resolver cases](../../lib/mixfix/mixfix_test.ml) read
`∣ a + f ∣ b ∣ ∣` with the inner bar as an argument of `f`, keep
`∣ f a ∣`, and reject `∣ f ∣ b ∣`. A reduced Agda module with a pair inside
the truncation agreed with Agda 2.8.0. The helpers moved to
[`Delimiters`](../../lib/mixfix/delimiters.ml), whose
[specification](../../lib/mixfix/delimiters.agda) proves the opening
test sound and complete for its candidates.
