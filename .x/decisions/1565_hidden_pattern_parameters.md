# Keep hidden pattern parameter diagnostics together

A pattern synonym can repeat an implicit parameter's name as a label.
In `{x = x}`, keep the token after `=`. The parser used to shadow the
first token and repeat the missing-name check inside the parameter loop.
Read a hidden parameter in one helper and use the same check on both
sides of `=`. Check for a name before comparing spellings, and compare
before consuming the name. This preserves the diagnostic and its location
even when layout hides the next token. Instance parameters still go
directly to the closing delimiter after the first name.

## Comparison with d7fefd40a

Reuse the [27,463 inputs](1560_clause_item_sequences.md) and add 7,200
combinations of five prefixes, five labels, six separators, eight names
and six endings. These include comments, malformed bytes, instance braces,
layout changes and EOF. Source bytes, tokens with locations, lexical
diagnostics, syntax and parser diagnostics matched byte for byte. The
34,663 outcomes included 9,381 parses, 25,280 errors and two resource
failures.

Sweep depths 0 through 10 and node limits 0 through 64 for twelve pattern
synonyms. Both parsers returned 1,480 successes, 5,760 identical errors
and 1,340 resource failures. With `OCAMLRUNPARAM=l=32768` and depth 8,
both retained the original tokens and the second name's position for
each of 50,000 labelled parameters in one declaration.

## Native measurements

Use OxCaml 5.4.0-ox9 with `-O3` on an Apple M5 Pro. Reuse scanned tokens
and compare the results of `Parse.parse`. Warm each parser eight times,
collect the major heap before each pair, and alternate which parser runs
first over 30 batches per pair in one process. Each batch makes eight
calls for successful inputs and 5,000 for rejected inputs.

- Plain, hidden, label and instance repeat `f x = x`, `pattern p {x} = c x`,
  `pattern p {x = x} = c x` and `pattern p ⦃ inst ⦄ = c inst` on 1,000 lines.
- Long repeats `{x = x}` 2,048 times in one declaration. Real is the pinned
  standard library's `Data/Nat/Base.agda`.
- Rename uses `pattern p {x = {- gap -} y} = q`. Missing uses
  `pattern p {x =\ny = q` with a newline after the equals sign. Limit
  parses `pattern p {x = x} = c x` at depth zero.

Rounded bytes per call were identical in both builds, including the
wrapper that captures errors. Pairs show CPU milliseconds before/after.
The change compares medians. Real rose 1.23% despite five of seven
pairs running faster, so these timings support no general speed claim.

| Input | Bytes | Change | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| plain | 544,201 | -1.06% | 118.713/117.864 | 118.430/118.856 | 116.202/116.821 | 118.046/117.833 | 118.428/116.523 | 119.100/117.167 | 115.919/116.269 |
| hidden | 528,201 | -0.64% | 169.776/168.684 | 167.836/167.864 | 169.397/167.474 | 173.025/171.996 | 172.321/172.534 | 168.728/166.590 | 170.704/168.868 |
| label | 552,201 | +0.40% | 186.196/187.212 | 188.662/188.230 | 189.458/188.584 | 184.787/185.754 | 185.963/184.015 | 188.135/187.173 | 186.435/185.334 |
| instance | 528,201 | +0.01% | 171.046/168.156 | 169.823/171.062 | 171.361/171.334 | 168.844/168.794 | 171.105/171.193 | 172.142/172.873 | 168.573/169.213 |
| long | 221,649 | -0.50% | 67.395/67.215 | 67.681/67.095 | 68.101/67.698 | 69.300/69.102 | 70.464/68.620 | 67.731/67.759 | 68.419/68.987 |
| real | 177,768 | +1.23% | 41.957/43.095 | 41.440/41.204 | 40.792/40.731 | 44.192/43.952 | 41.955/41.641 | 43.227/42.474 | 42.354/42.664 |
| rename | 256 | -0.55% | 79.309/79.895 | 78.326/78.253 | 76.014/76.135 | 75.573/75.461 | 75.376/75.344 | 77.722/77.792 | 76.840/76.419 |
| missing | 232 | -0.41% | 69.350/69.138 | 66.098/65.702 | 69.228/69.247 | 66.466/66.861 | 64.916/65.526 | 69.020/68.207 | 68.339/68.060 |
| limit | 176 | -0.18% | 28.179/28.031 | 28.096/28.303 | 27.813/27.764 | 27.253/27.247 | 26.432/26.502 | 27.236/27.274 | 28.060/27.784 |
