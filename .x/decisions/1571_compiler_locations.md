# Keep the source location in verification errors

The native test failure excerpt started at the first recognized error
heading. For an OxCaml error this dropped the filename, line, source
and underline even if the excerpt had room for all of them. A following
command could then fill most of the display.

Track the most recent compiler location across numbered source lines
and carets. Drop it on other messages, including warnings. Include it
only when the complete first error line still fits. Keep the existing
stream priority, UTF-8 boundaries and byte limit.

The regression failed before the change. With OxCaml 5.4.0+ox, compiling
`let label : string = 12` produced a real error at line 1, characters
21–23. Between two 20,000-byte noise lines, both the 1,600-byte and
8,000-byte windows started with the complete diagnostic. The 21 progress
tests also check a smaller budget, a preceding warning and both streams.
