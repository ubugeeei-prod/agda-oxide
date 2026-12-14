# Check complex, large and many-file projects in under a second

The project owner set a target of less than one second for three kinds
of input: very complex implementations, projects with very many files
and dependencies, and very large files. The
[baseline](../bench/history/2026_12_14_sub_second_baseline/README.md)
measured 7.8 to 11.6 s for single Cubical roots and an exhausted budget
after 68.6 s for a root importing 810 checked modules. Agda 2.8.0 took
145.5 s from source on one of them and 6.4 s with interface files.

Constant-factor tuning cannot close a factor of ten on its own. Hashing
in the identity tables is worth about 3% and the collector takes about
a third of the samples. Three independent levers remain, in order:

1. **Reuse checked modules across processes.** A warm check must not
   repeat the closure. [Decision 0216](0216_parallel_checked_imports.md)
   already restores a checked prefix from a private image inside one
   process, keyed by the ordered paths and bytes of its inputs, and
   refuses images from disk or callers. A persistent store needs a
   memory-safe decoder instead of `Marshal`, a key covering the
   executable, options, library flags and every input byte, a bounded
   size, and a fresh check on any mismatch, failure or exhaustion.
   Never store an incomplete check.
2. **Check independent modules of one closure in parallel.** `--jobs`
   only splits roots today. The import graph of
   `Cubical.Data.Int.Properties` has wide layers below its algebra
   modules. This needs either one store shared across domains or a
   merge of checked stores, the obstacle that
   [decision 0093](0093_sharing_checked_imports_proposal.md) records.
3. **Remove hot spots inside a module.** `Cubical.Algebra.AbGroup.Base`
   alone retires 44 G instructions, mostly around the `autoUARel`
   macro and the `HomGroup` record proofs. Profile them per
   declaration, then reduce allocation and repeated quotation.

The shared typing budget also needs a decision. Every module of the
810-module root checks alone, yet the closure exhausts one budget.
Charging each module its own budget would keep the bound per input
and make a large project checkable. That changes the resource contract,
so decide it with the persistent store, whose entries must record the
budget they consumed.

## Open questions

- Which serialization format and integrity scheme should the store
  use, and where does it live? It must stay outside library APIs, with
  file I/O at the executable root.
- How should a store entry compose with the in-process images of
  decision 0216 and with the language server's document state?
- Which per-module budget preserves the existing exhaustion tests?
