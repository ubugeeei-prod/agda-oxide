# Repeated operator delimiters

Compare 6271f06f and the [resolver change](../../../decisions/0975_repeated_delimiters.md)
in isolation with OxCaml 5.4.0+ox development builds on Darwin arm64.
Copy Cubical v0.9 Functions.Morphism into `morph.agda`, name the module
`morph`, add the library flags as OPTIONS and parenthesize the middle
three operands in each five-operand chain of `∙∙`. Both builds checked
ten definitions with identical output.

Time fresh processes with `/usr/bin/time -lp agx check --include <cubical>
--include <dir> <dir>/morph.agda`. Discard a warm-up pair and alternate
order across [seven pairs](checks.csv). Standard library batches ran
concurrently.

| Median | Baseline | Changed |
| --- | ---: | ---: |
| Wall seconds | 0.06 | 0.06 |
| User seconds | 0.05 | 0.05 |
| Peak RSS bytes | 25,214,976 | 25,296,896 |
| Retired instructions | 503,288,863 | 503,110,291 |

Median peak RSS rose by 80 KiB. The differences in peak RSS and
instruction counts were within run-to-run variation.
