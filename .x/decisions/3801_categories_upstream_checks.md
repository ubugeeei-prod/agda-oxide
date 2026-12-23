# Check the twelve agda-categories budget failures with Agda

Agda 2.8.0-3d04bac accepted all twelve roots in the
[survey](../bench/history/2026_12_23_bottlenecks/remaining.tsv).
Keep all twelve in the target. An Ag2O resource error on one of
their dependencies gives no grounds for excluding an importer.

Copy the src directories from agda-categories at
`02be9337ad5bf0dedae84cefd58b11f25b18855a` and the standard library at
`2a5a0dec0a3cb5c87468ce101388a513d39dbf10` to categories and standard.
Use the table order, with a fresh process per row and shared Agda
interfaces. The first row starts with clean sources. The two trees
still matched the pinned sources after all runs, excluding .agdai
files. Other checks ran concurrently.

```sh
rtk proxy /usr/bin/time -lp agda --no-libraries -i categories -i standard \
  "categories/Categories/$module_path.agda"
```

Replace the dots in each module suffix with slashes to obtain `$module_path`.
Each process exited 0. These timings include loading shared interfaces
where available and are not standalone cold timings.

| Suffix after Categories | Wall s | User s | Peak RSS bytes |
| --- | ---: | ---: | ---: |
| `Category.Complete.Properties` | 321.14 | 187.80 | 1,553,694,720 |
| `Category.Cocomplete.Properties` | 66.59 | 50.09 | 1,483,964,416 |
| `Adjoint.AFT` | 13.24 | 9.27 | 816,349,184 |
| `Category.Construction.Properties.Functors` | 8.11 | 6.63 | 602,865,664 |
| `Category.Construction.Properties.Presheaves` | 138.67 | 100.46 | 2,057,961,472 |
| `Category.Construction.Properties.Presheaves.Complete` | 42.72 | 11.74 | 705,953,792 |
| `Diagram.End.Parameterized` | 262.33 | 102.72 | 2,304,606,208 |
| `Diagram.End.Fubini` | 95.69 | 24.24 | 2,066,530,304 |
| `Functor.Monoidal.PointwiseTensor` | 244.79 | 160.17 | 3,660,939,264 |
| `Category.Construction.SymmetricMonoidalFunctors` | 49.68 | 10.98 | 978,206,720 |
| `Category.Monoidal.Construction.Kleisli.CounitalCopy` | 216.29 | 93.77 | 2,210,168,832 |
| `Category.Restriction.Construction.Kleisli` | 12.83 | 10.05 | 868,384,768 |

For example, Ag2O still exhausted its budget at 213:47 of
Diagram.End.Parameterized when checking either that module or
Diagram.End.Fubini with the [identity change](3793_identity_projected_calls.md).
Agda accepted both. Can conversion avoid repeating the comparison of
the mapped end morphism in the last steps of the commutativity proof?
Do not add either root to coverage on the strength of this replay.
