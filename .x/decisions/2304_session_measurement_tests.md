# 2304. Test the editing benchmark's position and summary conventions

The proof inventory on 3b2c6e53f stopped at the new LSP session
benchmark because no matching test file existed. Check two properties
independently of process timing. A supplementary character is one edit
and two UTF-16 units. Each metric sorts times and detail counts separately
and converts only times from nanoseconds to milliseconds. The two native
cases, bench formatting, lint and the source length check passed. These
cases leave transport and server behavior to the existing integration
tests. Should a future workload exercise non-BMP edits over stdio too?
