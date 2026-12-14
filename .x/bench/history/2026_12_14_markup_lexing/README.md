# Markup lexing on ordinary sources

The `--html-syntax` lexer adds a mode check to every token of `scan_one`. A
file without the option never enters markup, so the check is all that it
pays. Compare the scanner before and after the change on the same input.
Both are built in one release executable from the pinned OxCaml, and they
alternate in each pair. The input is the 149 `.agda` files under `lib/agda` and
`agda-oxide` joined: 1,857,448 bytes and 722,599 tokens.
Both scanners produced the same token count. Each sample is the best of 15
batches of 20 scans.

The host load average was about 50 during the run, so single pairs vary from
0.71 to 1.28. The median ratio of the 12 pairs is 1.035. The best
batches were 16.032 ms before and 16.768 ms after, which is
4.6% slower. Neither scanner allocates per token: the
mode stack stays empty and the leading-pragma check stops at the first
declaration. Keep the [paired samples](samples.csv).
