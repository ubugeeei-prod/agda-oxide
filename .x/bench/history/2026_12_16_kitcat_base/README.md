# Kitcat base and trait modules

[Decision 2138](../../../decisions/2138_kitcat_base.md)

## Original modules

Use `check --jobs 1 --diagnostics compact --eval-mode MODE --include ROOT FILE`
with Kitcat's original `src` root and package flags. After the signature
and display changes the reference, cached, native and projection modes
agreed on each row. Agda 2.8.0 accepted the same sources with
`--no-default-libraries --double-check` using a copy of the package
library file and original input paths.

| Path under src | Definitions |
| --- | ---: |
| Core/Base.lagda.md | 53 |
| Core/Trait/Foldable.lagda.md | 15 |
| Core/Trait/Group.lagda.md | 21 |
| Core/Trait/Map.lagda.md | 14 |
| Core/Trait/Monoid.lagda.md | 9 |
| Core/Trait/Quiver.lagda.md | 41 |
| Core/Trait/Semigroup.lagda.md | 6 |

Seventeen controls covered variable signatures, aliases and nested
displays. Four were accepted. Invalid domains, unknown sorts, direct
and indirect cycles, unknown names, a separated dot and unused
variables were rejected. For the sort controls the flags match Kitcat's
`--erased-cubical -Werror -WnoUnsupportedIndexedMatch`. Ag2O can
still refuse an undecided warning where Agda identifies the warning
or scope error more precisely.

Six more controls covered absurd lambdas. A do result, a parenthesized
lambda with trivia and a lambda with a preceding binder succeeded. A
nonempty domain, an absurd pattern on the surrounding clause and
an illegal later clause failed. The four evaluators agreed with Agda
on all 23 outcomes. The standalone specification in
`declarations/display_forms.agda` passed Agda double checking and
all four evaluators with 17 definitions.

Core/Kan passed ordinary Agda checking. Agda's extra double check
failed in Core/Sub at 24.27 with RelevanceMismatch. After the lambda
change the isolated Ag2O build still stopped at UselessPublic in
Core/Kan. These two modules are excluded from the table.

## Measurements

Run reference mode in fresh processes with `/usr/bin/time -lp`.
A is bac80b47, B adds the signature and display changes, C also
classifies absurd lambdas in right-hand sides. Compared runs produced
byte-identical stdout for each input.

| Input | Build | Wall (s) | User (s) | Peak RSS (bytes) | Instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Core/Data/Sigma/Type | A | 0.00 | 0.00 | 12386304 | 55541089 |
| Core/Data/Sigma/Type | B | 0.00 | 0.00 | 12517376 | 54592027 |
| Core/Data/Sigma/Type | B | 0.00 | 0.00 | 12517376 | 54439666 |
| Core/Data/Sigma/Type | A | 0.00 | 0.00 | 12386304 | 54306939 |
| Core/Base | B | 0.01 | 0.01 | 19496960 | 109245526 |
| Core/Base | C | 0.01 | 0.01 | 19464192 | 109210177 |
| Core/Base | C | 0.01 | 0.01 | 19529728 | 109342730 |
| Core/Base | B | 0.01 | 0.01 | 19546112 | 108828806 |

The first comparison increased peak memory by 131,072 bytes. In the
second the median instruction count rose by about 0.22%. No timing
difference is distinguishable at this precision.
