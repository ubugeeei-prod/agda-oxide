# 1714. Organize instance search tests by the search operation

Keep the `instances_test.exe` runner and its `instances` suite.
Register the cases from modules for indexed search, candidate
visibility, candidate trials, registered fields, and generalized
search. Share the existing class source across the applicable
case modules. The overlapping-candidate cases retain the
exhaustive checks against the Agda overlap insertion model.

The previous 2,639-line file becomes a seven-line driver and
companions of at most 593 lines. Ordered progress for all 93
cases matches byte-for-byte, including the check of 1,901,462
overlap cases. The pinned build, `@fmt`, and `@lint` pass.
