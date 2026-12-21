# 3134. Retain a plain map around a blocked application

Keep the original call for readback when a plain map unfolds into
a different application waiting on an undefined function. Require all
three identifiers to be in the completed prefix. This preserves the
small call instead of expanding its blocked image during renaming.
The image stays available to ordinary forcing and retry. Rigid and
metavariable blockers, active rewriting, capture, endpoints and
sealed callers retain their previous behavior.

How far does this take the downstream finite constructions? See the
[measurements](../bench/history/2026_12_21_retained_blocked_maps/README.md).
