# Nested torus faces

The [face check](../../../decisions/1035_torus_face.md) brings owned
feature agreement to 981 of 1,067. Upstream Cubical stays at 475.

Use the [paired procedure](../2026_12_13_applied_fields/README.md#equal-output-control)
with HITs.FiniteMultiset.Properties and HITs.S2.Base. Both builds
printed 52 and 4 definitions with identical output. Against cd2ccdba
across [eight pairs](pairs.csv), median wall and user time moved
from 910 and 860 ms to 885 and 855 ms. Median peak RSS rose from
129,933,312 to 129,974,272 bytes. Other checks ran concurrently.
