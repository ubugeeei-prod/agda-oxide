# Checking local pair patterns against a dependent result

Release builds `fixedHead` (08421e93a) and `laterPP` ran the four
agda-prelude controls from the [functor measurements](../2026_12_18_local_functor/README.md).
All output matched in the [first run](controls.tsv) and [repeat](repeat.tsv).
User CPU was 0.35 to 0.36 s on both builds. Wall time ranged from 0.37
to 0.39 s before and 0.37 to 0.38 s after. Peak RSS reached 56,180,736
and 55,934,976 bytes respectively.

The original HoTT-UF-Agda.lagda failed at 12147:42 when a local proof
matched two nested pairs. Reference mode now checks 2,698 definitions
in 59.69 s with peak RSS of 9,438,445,568 bytes. This remains expensive.
The failing baseline exits early and cannot serve as a timing comparison.
