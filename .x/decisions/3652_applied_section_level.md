# Check the level of a section applied to a single record

A section can leave `m Γ x ⊔ a = n Γ` and an exact comparison
`m Γ record = a` after application. Checking both ends of a transport
can give two independent witnesses. A direct application has only
one, even if conversion repeats it.

At the end of a declaration in unique inference, try the constant
level a when every remaining equation besides the join is an exact
application at one origin, outside the binder. Keep the existing
128-equation search and 32-slot limit. Require the original contexts,
an eta record, fresh unfrozen holes and no retained parameters in
place of those holes. Check the whole pending set in one reversible
trial. The adjacent lemma shows that the candidate satisfies the
join and application. It makes no claim of uniqueness.

Agda 2.8.0 double checked the reduced composition example and
rejected the wrong result type and missing application. The previous
build rejected all three. The four release evaluators now agree with
Agda on all three. The two Equality tactic roots still check.
All 203 focused cases passed. The workspace check passed 8,823
native tests and 477 safe specifications.

The larger Empty-modal example still stops at 449:77 in reference
mode. Which part of the surrounding context prevents this trial?
No coverage change.

The first controls used 10.8% and 2.9% more user CPU respectively.
The repeats changed by −0.4% and +3.7%. Mean instruction counts
changed by less than 0.2% in each comparison.

See the [control measurements](../bench/history/2026_12_23_applied_section_level/README.md).
