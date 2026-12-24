# Keep the name of a wide call only when it is no larger than its image

Decisions [3783](3783_wide_pattern_calls.md) and
[3793](3793_identity_projected_calls.md) keep the name of a call with 5 to 32
arguments in a solution instead of copying its image. They did not compare the
sizes. `Bicategory/Construction/Spans/Properties` of agda-categories and
`SyntheticHomotopyTheory/Circle/Induction` of TypeTopology ran out of steps from
`17cefacfb` on. Their solutions kept names larger than the image, and every use
evaluated them again.

| Module | Frequent call | Name | Image |
| --- | --- | ---: | ---: |
| `Spans/Properties` | `Span.P` | 28 | 10 |
| `Circle/Induction` | `UF.Equiv.c` | over 4,096 | 553 |
| `SolutionSet` | `W.X` | 9 | 213 |
| `End/Parameterized` | `identity′` | 913 | over 4,096 |

The last two modules need the name. `Rename_calls.prefer_smaller` now decides:

- The name stays when it has no more nodes than the image. A name of 4,096 nodes
  or more never stays.
- A deferred image is computed first, within the 8,192 steps that reading it
  would get. If that is not enough, the name stays.
- Under a sparse inverse an image that was computed just now is copied unless it
  has at least 4,096 nodes. With only the first rule `Spans/Properties` still
  ran out of steps, at 35:5.
- Under the identity a ready image is copied unless it is a projection, as in
  3793.

Counting reads values as they are and unfolds nothing. One step pays for eight
nodes.

Rejected variants, each of which fails a module that passes now:

- Counting only 512 nodes kept both names of over 4,096 nodes in
  `Circle/Induction`.
- Requiring an image of 16 times the name lost `End/Parameterized` and
  `SymmetricMonoidalFunctors`.
- Always keeping a deferred call under the identity lost `Circle/Induction`.

[Measurements](../bench/history/2026_12_24_smaller_names/README.md).
