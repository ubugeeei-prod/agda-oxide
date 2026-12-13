# Follow path-valued fields in direct splits

The recursor in HITs.Localization.Properties takes an ordinary
argument before the interval in `p s i`. Its endpoints are applications
of `g` and `h`. At the line constructor all three are functions stored
in that constructor. Counting the ordinary application as another
interval lost this descent.

Share the [applied field test](1016_applied_fields.md) between the
declaration and direct split. Keep nested splits restricted. In
termination checking require a direct variable application for
`p s`, an unrefined field head and one application on each endpoint.
Look for all three heads among the ordinary fields of the same line
or square. Exclude interval slots. Keep both applications in the
result shape and scan arguments for recursive calls as before.
For bare endpoints the earlier dimension bound is unchanged.

Agda 2.8.0 with double checking and agx check the reduced copy
operation. Repeating the whole line fails termination. Using the
outer coordinate in place of the new one fails the endpoint check.
See [package results](../bench/history/2026_12_13_localization/README.md).
