# 2942. Compare partial applications under shared binders

When comparing arguments of matching application heads during rewrite
abstraction, peel matching relevant lambda binders. Lower the candidate
into the context of the needle before comparing partial applications.
Keep shared binders, reject uses of intervening binders, and preserve
the existing checks for placeholders and unsolved terms.

The parent variable case passes. Capturing either a shared hidden variable
or an intervening variable fails here and in upstream Agda. Lint and
1,269 named cases passed after integration. Can the equality proof in
Kripke.Kripke supply the missing hidden argument of a congruence map? See the
[measurements](../bench/history/2026_12_21_partial_argument_binders/README.md).
