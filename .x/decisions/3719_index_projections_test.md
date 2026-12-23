# Keep the record projection cases with the extracted rules

After 71bef4391 the implementation inventory requires a test for
index_projections. Move the three existing cases as one group and
register them in their original position. The cases exercise an
unchanged projection, propagation to a later equation, and section
parameters. Keep the rejections for missing eta, recursive fields,
changed indices, and the without-K restriction.

The three case bodies match the previous suite byte for byte.
The native indices suite passed. No package count changes.
