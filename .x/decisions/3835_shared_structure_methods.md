# Check the store before opening methods over a shared structure

In Kleisli.CounitalCopy the monoidal category contains a structure
application, a rigid parameter and eleven methods. Near 114:26 the
checker expanded these methods to search for dependencies that might
delay a solution. The diagnostic run had 13 local slots at that point.
All were solved. A trial with the store scan reached the end of the file.

Recognize a completed call and a rigid parameter followed by four to
sixteen methods, reading the reversed fields without forcing them.
Use [the existing scan](3828_settled_nested_records.md) only for unique
inference with retained calls in an ordinary file, outside opaque blocks
and solution trials. Recheck the kept parameters and every local slot.
If that fails, retain the ordinary dependency query. Conformance and
field adoption still run. The [read sequence model](3834_record_dependency_readback.md)
covers repeated dependencies in the same store.

The regression failed on the previous build. Four modes now check
a waiting input, its solution and retraction, an incomplete global
and an endpoint read. Release passed 215 metas cases and the level
differential. The incremental check passed 804 safe specifications
and 9,014 native tests. The new read sequence proof also passed
separately. Recheck each Kleisli root across modes before counting it.

See the [control measurements](../bench/history/2026_12_24_shared_structure_methods/README.md).
