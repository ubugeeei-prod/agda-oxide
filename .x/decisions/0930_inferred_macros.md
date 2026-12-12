# Register macros with inferred signatures

At 2c15957b, 641 checks on Cubical f92da774 first stopped at
Displayed.Record line 227. Its macro aliases a function without
writing the signature again. Only explicit signatures checked the
hole type and registered the macro. This also let `macro copy = zero`
pass as an ordinary value.

After inferring a definition, use the same registration step as a
signature in the current macro block. Agda 2.8.0 and all four agx
evaluators accept an alias that quotes 4, reject a proof that it
produces 5 and reject the non-tactic alias. The original module
now reaches `quoteωTC`. Extending operand capture to this operation
still left a withheld reflection, so that experiment is excluded.
See the [paired control](../bench/history/2026_12_13_inferred_macros/README.md).
