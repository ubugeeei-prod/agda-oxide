# Retain checked record indices under local binders

Opening a field indexed by a constructed record forced the elaborator to
quote an expanded hierarchy of projections at multiple stages of checking
Categories.Bicategory. Retain the first field's checked syntax in the
context and shift it under the receiver when constructing the projection.
For a single named receiver whose record owns the projection, recover the
ordinary hidden parameters from its type. Still check the explicit argument.
Substitution into each member shifts local terms under its remaining binders.

For positivity, limit preservation to applications of earlier globals to
plain level variables in the first domain of a record constructor. Earlier
definitions cannot mention the current block. Scan the preserved indices
and normalize the other indices and the rest of the telescope as before.
Use the original paths for active rewriting and operand capture.

The applied module, positivity, record and context tests passed 134 cases
including differential checks. Agda 2.8.0 with --double-check accepted the
reduced example and rejected the incorrect endpoint and negative occurrence.

## Work and memory

Apple Silicon, pinned OxCaml, /usr/bin/time -lp, check --jobs 1
--diagnostics compact with the agda_categories/src and standard_library/src
roots. At fb832f99 reference exhausted the default step budget after 30.19 s
with maximum RSS 996753408 bytes. With the change each evaluator checked
167 definitions in Categories/Bicategory.agda.

| Mode | Elapsed s | User s | Maximum RSS bytes |
| --- | ---: | ---: | ---: |
| reference | 5.49 | 4.50 | 474218496 |
| cached | 4.50 | 4.29 | 473219072 |
| native | 5.45 | 4.44 | 474021888 |
| projection | 5.08 | 4.69 | 465944576 |

For Categories/Category/Monoidal/Instance/Cats.agda, reference printed the
same four definitions throughout. The paired runs show no clear speedup.

| Build | Elapsed s | User s | Maximum RSS bytes |
| --- | ---: | ---: | ---: |
| fb832f99 | 1.91 | 1.76 | 276561920 |
| Compact | 1.87 | 1.74 | 275922944 |
| Compact | 1.95 | 1.79 | 276168704 |
| fb832f99 | 1.84 | 1.72 | 276447232 |

Adding a tree field to Box in the test and nesting 17 calls to
`dup t = pair t t` in make exposes a step-count regression. At 600,000
steps both reference runs check 19 definitions, from 0.30 s and 97091584
bytes to 0.02 s and 11042816 bytes. At 500,000 steps only the previous
build finishes. Repeated visits to shared syntax still cost steps.
