# 3486. Keep solved inputs covered by a constructor field

In an equation of the form `?F Γ (?s Γ) = suc (g Γ)`, scanning
the normal form of a solved input for absent variables may open
a large proof. A closed solution applied to bare variables can use
only those variables. If every input is covered by the retained
field, leave all of them for conversion. This observation neither
assigns the metavariable nor establishes the equation.

Require a completed call and ordinary unique inference outside
rewriting, capture and interval checks. A missing variable still
takes the normal pruning path. The test checks both outcomes and
observes that the covered case leaves the deferred field untouched.
Can termination check that same proof without materializing it? See the
[measurements](../bench/history/2026_12_22_solved_constructor_inputs/README.md).
