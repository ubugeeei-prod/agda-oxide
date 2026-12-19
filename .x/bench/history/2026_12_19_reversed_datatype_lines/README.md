# Constant lines at closed datatypes

[The reversed line test](../../../decisions/2718_reversed_datatype_lines.md) ran with 356 unification cases.
Quotation (32), instances (153), elaboration (151), expression (162),
metaprograms (135), definitions (61) and both interval and reflection
differentials passed.

[Alternating reference runs](controls.tsv) checked all 17 definitions
of Meta.Marker with one worker. A with the projected sorts change and
B with this rule averaged 2.495 and 2.365 seconds of user CPU and
peaked at 155,992,064 and 155,910,144 bytes RSS. Concurrent load
varied substantially. No package path is added.
