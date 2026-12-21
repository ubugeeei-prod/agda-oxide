# Resolve a record pattern among data constructors

On the pinned release compiler, the previous checker rejects a map
over a dependent pair at its pattern binder. The new checker verifies
all 14 definitions. Agda 2.8.0 with double checking accepts that
input and rejects a wrong field, a data carrier, and a second record
candidate. The new checker rejects all three as well. The data-carrier
diagnostic points at the later argument instead of the pattern.

In Graded Type Theory the pinned substitution introduction for
`Quotient` now gets past the binder at 417.28. It stops on the output
constructor at 418.24. This is not a coverage addition.

[Paired controls](controls.tsv) use the test prelude and 512
`relay` functions checking `map (λ (a , b) → b , a) rel` directly.
The last negative instance reverses the fields. Run the release CLI
with one reference job and compact diagnostics. In ABBA order
`proj114n` at `b12185228` and `q120n` with the binder change
both check 1,546 definitions and reject at 1560.52. Positive user
times were 0.02–0.03 s before and 0.03 s after, with no measurable
change on the negative control at 0.03 s. Peak RSS stayed below
29.2 MB. The lint build and 1,387 named cases passed.
