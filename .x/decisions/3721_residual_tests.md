# Keep pricing and sampling tests with the residual modules

After 3b5da4620 the module inventory needs tests for residual
and residual_sample. Keep admission as the test executable.
Register the sampling cases between the pricing and window cases
so that the order of the existing checks stays the same.

The release suites passed 26 admission cases and 25 projected
family cases. This move changes no package verdicts.
