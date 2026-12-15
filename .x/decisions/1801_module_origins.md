# 1801. Make a short qualifier traceable in the caller

Use a short local name within a domain and PascalCase for a compound
name. Keep the link to the snake_case source in the consumer. For example,
Spines in the conversion rules names Unify_spines, which maps directly
to unify_spines.ml. A reader should be able to find that binding in the
source without looking up an implicit compiler option. In the launcher
the two explicit background operations share a function-local TestRun
binding. Existing clients retain their compiled module names.

The [Dune directory setting](https://dune.readthedocs.io/en/stable/reference/dune/include_subdirs.html)
keeps subdirectories out of source-level module paths. We kept it during
the core and elaboration moves to preserve the existing libraries and
test entry points. There is no build speed claim. The import convention
is independent of that setting.

The five kernel suite traces matched in decision 1800. After the
directory moves, the combined build, formatting and strict line checks
passed and all 22 launcher cases passed, including the native verdict
and explicit background tests.
