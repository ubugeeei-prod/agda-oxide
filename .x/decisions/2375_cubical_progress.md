# Keep the progress page in sync with the coverage table

Website run 49995577800 stopped at the first indented project row.
Recognize just the README's optional subproject marker and keep it
outside the report link. Other unexpected prefixes still fail the build.

The release comparison now gives counts in prose. Derive the percentage
from those two counts, rejecting a zero denominator or an out-of-range
result. Keep the old release separate from the current upstream row.

A Node 24.22.2 probe of renderProgress reproduced the failure and then
rendered all ten rows, four nested projects, one upstream entry and
172 / 1,091 (15.77%) for v0.9. The unknown prefix, missing comparison,
zero total and excessive numerator controls failed as expected.
The existing browser check covers the comparison with JavaScript off.
