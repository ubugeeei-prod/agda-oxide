# Record eta differential

The proof lane looks for wrong acceptances with generated programs that are
compared against pinned Agda 2.8.0. This record covers records under each
eta setting. Instance search, splitting coverage, positivity, and
termination have their own lanes and generators.

## What is tested

The "record eta differential" case in
[`records_test.ml`](../../agda-oxide/semantics/elab/datatypes/records_test.ml)
generates 3,000 modules from seed 2. Each module declares one record `R`
with zero to two fields of type `ℕ`, `Bool`, or `ℕ → ℕ`. A field is
irrelevant one time in five. The record has a constructor `mk` three times
in four. It has no directive, or `eta-equality`, `no-eta-equality`,
`no-eta-equality` with `pattern`, `pattern` alone, `inductive`, or
`coinductive`. One or two uses follow:

- eta expansion, `(x : R) → x ≡ mk (f0 x) (f1 x)` by `refl`;
- any two values equal, `(x y : R) → x ≡ y` by `refl`;
- a match on the constructor or on a record pattern, sometimes with the
  lemma that the match computes on a variable;
- a definition by copatterns, sometimes compared with a constructor
  application by `refl`;
- record update, sometimes with `record x { f0 = f0 x } ≡ x`;
- two constructor applications that differ in the last field, which is
  bound irrelevantly;
- a pattern lambda that rebuilds its argument.

Pinned Agda 2.8.0 accepts 1,590 cases and rejects 1,410. The rejections are
`UnequalTerms`, `VariableIsIrrelevant`, `SplitOnNonEtaRecord`,
`SplitOnCoinductive`, `ComatchingDisabledForRecord`, and
`ProjectionIsIrrelevant`. agx agrees on every case. An unpinned run of 1,500
cases from seed 1 also agreed on every case (796 accepted, 704 rejected).
The test pins the verdicts and the digest of the sources. `AGX_RECORDS_DUMP`,
`AGX_RECORDS_SEED`, and `AGX_RECORDS_COUNT` write the cases of another seed
to a directory, with agx's verdicts, so the oracle can check them.

This is executable conformance evidence on generated inputs. It does not
cover recursive records, records with parameters or indices, instance
fields, `with` on records, or eta for records nested in records.
