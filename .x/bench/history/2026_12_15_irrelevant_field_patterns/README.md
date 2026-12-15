# Pattern matching on irrelevant constructor evidence

At baseline `504ccee7a`, the PS-Lenses `Domain/QList.agda` check
stops at 31:20 when a pair pattern reaches the evidence beneath an
irrelevant constructor field. Agda 2.8.0 accepts the original module
at `c528a6b8` with `--no-libraries --double-check`. The
[change](../../../decisions/1547_irrelevant_constructor_evidence.md)
moves the checker to a separate unresolved implicit at 161:93 in
all four modes. The other 22 module outputs still match, and
PS-Lenses coverage stays at 20 of 23.

Run the [PS-Lenses replay](../2026_12_15_operator_copattern_operands/README.md)
with one process per module and default work limits. The
[clause checks](../../../../agda-oxide/semantics/elab/clauses/clauses_test.ml)
cover a pair pattern and an exhaustive nested natural-number match.
They also reject an incomplete match and the same pair pattern in a
definition returning a relevant value.

## Common checks

Compare baseline `504ccee7a` and this change with the pinned OxCaml
compiler on Apple silicon. Warm both builds and run the reference
command under `/usr/bin/time -lp` in before, after, after, before
order. Grothendieck uses agda-categories `02be9337`'s `src` as the
package root. The builds produce byte-for-byte identical results for
the 1,581 definitions in PS-Lenses `Domain.agda` and the 1,128
definitions in `Categories/Category/Construction/Grothendieck.agda`.

| Workload | Build | Elapsed s | User s | Maximum RSS bytes | Retired instructions |
| --- | --- | ---: | ---: | ---: | ---: |
| Domain | Before | 0.43 | 0.34 | 78069760 | 2584249462 |
| Domain | After | 0.41 | 0.36 | 77758464 | 2585394040 |
| Domain | After | 0.47 | 0.38 | 77758464 | 2586681706 |
| Domain | Before | 0.51 | 0.39 | 77594624 | 2585959403 |
| Grothendieck | Before | 7.87 | 7.16 | 863043584 | 62221281397 |
| Grothendieck | After | 9.85 | 7.47 | 860241920 | 62287376925 |
| Grothendieck | After | 8.09 | 6.99 | 863010816 | 62215713792 |
| Grothendieck | Before | 8.77 | 6.69 | 863518720 | 62185443200 |

Mean retired instructions changed by less than 0.1% in both
workloads. Elapsed samples include concurrent verification.
