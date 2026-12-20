# 2916. Read the declared sort of a nullary function result

For a declaration such as `cmp : A → A → Bool`, the generalized
telescope fixes the sort of the domain. The result has a checked
nullary datatype signature ending in `Set`. Use the same saturation
and universe check as for an indexed family after entering a binder.
Keep the check on the written type so a missing domain or result
still triggers the diagnostic for possible sort generalization.

The focused tests passed 340 cases including fatal-warning tests
for `_ → Bool` and `A → _`. Can a closed, higher universe be
recognized without normalizing arbitrary level expressions? See the
[measurements](../bench/history/2026_12_21_nullary_sort/README.md).
