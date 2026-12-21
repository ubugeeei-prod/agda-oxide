# Preserve free tails after matching projected indices

Graded Type Theory's Inversion.Erased stopped on line 59 while
comparing a nested pair head with an earlier parameter's field.
The release build with this change on `689fc5908` checks all
1,278 definitions in reference mode in 29.54 s user with
2,468,511,744 bytes peak RSS. Agda 2.8.0 checked the pinned
source in 28.50 s elapsed.

All four evaluators agree on the outcomes of [35 examples](examples.tsv)
checked by Agda 2.8.0 with double checking. Fourteen pass. The
21 rejections include two scope errors, incompatible projections,
an invalid absurd branch and a repeated equality split without K.

[ABBA controls](controls.tsv) use the same base and candidate on
4,096 nested splits with a bare parameter. Mean user CPU for
20,482 definitions was 0.295 and 0.285 s, with peak RSS rising
from 79,609,856 to 80,199,680 bytes. The final bad equality at
8201:58 cost 0.305 s for both, with peak RSS of 80,199,680 and
80,052,224 bytes. The first pair had higher wall time under load.

Lint and 1,809 native cases passed. A second release build including
`a7a7700d1` passed lint and 1,910 cases with the declarations suite.
