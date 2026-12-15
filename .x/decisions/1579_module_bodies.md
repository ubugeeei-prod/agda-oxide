# Read nested and clause-local module bodies together

After the name and any parameters, both forms require a visible `where`
keyword followed by a declaration block. Give that rule and its diagnostic
one owner in `module_body`. Keep the alias and `open module` checks before
it. File headers use a different expectation, and ordinary clause `where`
blocks handle inline `instance` specially.

## Checks against dfdf8b07c

Tests pin the missing keyword at EOF and at an outdented `where`, the
offending token inside an invalid body, and the application diagnostic
for `open module M where`. Add 2,400 cases to the
[previous comparison](1565_hidden_pattern_parameters.md) using four
prefixes, five names, five gaps, six keyword variants and four bodies.
The source bytes, token positions, concrete syntax and diagnostics matched
byte for byte across 9,622 successes, 27,439 errors and two resource
failures. Each added case allocated the same number of bytes on both
builds, totalling 1,583,520 bytes per build including result capture.

Vary the depth from 0 through 10 and node limit from 0 through 64 on
twelve examples including empty bodies, aliases and malformed declarations.
Both parsers returned 2,285 successes, 3,812 identical errors and 2,483
resource failures.

## Native measurements

On an Apple M5 Pro with OxCaml 5.4.0-ox9 and `-O3`, run both parsers on
the same scanned tokens. Warm each eight times and collect the major heap
before each pair. Alternate the order across 20 batches of eight parses
for successful inputs and 1,500 for failures. Pairs give CPU milliseconds
before/after. Allocation in rounded bytes per call matched on both builds.
Median CPU changes include small increases on both module forms.

Nested repeats `module M where` under a header, named repeats
`f = x module M where` and plain repeats `f = x where`, each 400 times
with body `x = y`. Real is the pinned standard library's
`Data/List/Base.agda`. Truncated stops at the nested module name.
Layout moves the clause module's `where` to column one. Limited parses
one named clause at depth one.

| Input | Bytes | Change | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| nested | 259,603 | +0.40% | 40.635/40.796 | 40.203/42.313 | 41.569/41.617 | 41.424/41.379 | 39.061/39.316 | 41.041/40.024 | 40.131/40.657 |
| named | 328,203 | +0.11% | 60.803/60.973 | 60.419/60.087 | 60.980/60.863 | 60.903/61.134 | 59.770/59.831 | 61.325/61.326 | 61.679/62.384 |
| plain | 305,803 | -1.27% | 54.747/55.161 | 55.064/55.131 | 57.670/56.079 | 56.584/56.188 | 55.868/55.135 | 55.947/55.460 | 54.809/54.716 |
| real | 424,843 | -0.05% | 65.748/67.093 | 65.318/66.414 | 63.941/63.866 | 66.296/64.768 | 66.103/67.195 | 66.419/65.512 | 64.478/65.718 |
| truncated | 528 | +0.56% | 12.217/11.934 | 11.873/11.930 | 11.792/11.858 | 12.099/11.988 | 11.651/11.795 | 11.556/11.478 | 11.479/11.473 |
| layout | 448 | +0.55% | 16.721/16.831 | 16.402/16.532 | 16.442/16.554 | 16.259/16.316 | 16.160/16.238 | 16.611/16.762 | 16.527/16.496 |
| limited | 176 | +0.92% | 5.415/5.342 | 5.454/5.504 | 5.805/5.903 | 5.382/5.381 | 5.430/5.382 | 5.571/5.580 | 5.927/5.889 |
