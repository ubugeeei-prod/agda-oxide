# 3015. Retain declared instances in a partially applied module

Opening an outer module before supplying the parameters to its
nested module can drop a named instance. Keep the declaration on a
partial copy when it still has explicit parameters, following Agda's
section application. Index the actual candidate only through the
ordinary registration checks after application. Retain the overlap
pragma. Do not promote unrelated declarations.

Hidden, unopened, non-instance and wrong-carrier controls all fail.
Can partially applied instance projections be treated in the same
way without changing candidate visibility? See the
[measurements](../bench/history/2026_12_21_nested_instance_copy/README.md).
