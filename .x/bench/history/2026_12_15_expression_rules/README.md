# Recursive expression rules

For [decision 1607](../../../decisions/1607_expression_rules.md), use
the original `agda-oxide/semantics/elab/expression.agda` bytes from
`d8dc5596b` for every build. The line audit in `db5a2373d` changed no
production semantics. Compare native builds with the pinned OxCaml.
Each fresh `Check.run` checked 217 declarations in 11,010 steps and
reported `Resource` at 11,009 steps in each mode.

Run reference, cached, native and projection in order on one source.
Include import resolution. Sum per-call CPU times for eight rounds after
two warm-up rounds. Alternate forward and reverse build order across
five trials. Record `Gc.allocated_bytes` per reference call. For each
build separately run five processes of eight rounds without warm-up
under `/usr/bin/time -lp` for retired instructions and peak footprint.

| Build | Reference bytes | CPU ms per 32 checks | Median instructions | Median peak bytes |
| --- | ---: | --- | ---: | ---: |
| Original | 15,131,528 | 291.774, 288.354, 249.661, 226.228, 244.865 | 2,316,827,531 | 17,940,888 |
| Recursive module | 15,787,240 | 342.965, 246.068, 299.085, 229.063, 240.263 | 2,343,288,064 | 17,351,064 |
| Shared functions | 15,185,024 | 346.064, 266.291, 348.501, 243.405, 232.936 | 2,303,846,164 | 17,039,768 |

The shared functions cost 53,496 extra reference bytes (+0.35%) against
the original. Median retired instructions fell 0.56% and median peak
footprint fell 5.02%. Median CPU rose 6.66% with wide variation between
trials. The recursive module had a lower CPU median but cost 655,712
extra bytes and 1.14% more instructions. Prefer the smaller allocation
increase and avoid a runtime cycle of module initializers.
