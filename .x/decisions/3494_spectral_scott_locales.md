# 3494. Check Scott domains and Sierpinski properties

The [nested pair dependency check](3492_closed_nested_pairs.md)
allows TypeTopology's Scott locale construction for Scott
domains to complete. Its importer in the Sierpinski locale
also checks. Verify both at `19e07c4d4` in all four evaluators
against the pinned sources and Agda 2.8.0.

Count just those two modules. The external memory monitor
stopped a separate attempt at `CompactElementsOfPoint`. Its
contents and further Lawson locale imports remain open. See the
[measurements](../bench/history/2026_12_22_spectral_scott_locales/README.md).
