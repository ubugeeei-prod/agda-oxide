# Context index threshold and rebuild

Record 0384 proved that `Context.lookup` returns the innermost binding
whether it scans `names` or consults a level index that agrees with the
names. Whether the index agrees depends on how it is maintained:
`push_name` keeps no index below level 32, builds one from
`List.rev names` when the level reaches 32, and adds each later name;
`with_names` drops the index below the threshold and otherwise replays
`push_name` over the new names from level 0.

[`context.agda`](../../agda-oxide/semantics/elab/scope/context.agda) models the
threshold as any positive number, the persistent map as a function, and
both folds as left folds over the reversed list. It proves:

- `foldl-reverse`: a left fold over `List.rev (newest :: older)` ends by
  processing the newest name.
- `build-agrees`: the index built at the threshold agrees with the
  innermost-binding model of the names.
- `push-valid` and `bind-valid`: below the threshold there is no index,
  and from it on the head index agrees with the names, after every
  `bind` and `define`.
- `renamed-valid` and `renamed-lookup`: the indices `with_names` installs
  are valid in the same sense, so lookups still agree with the scan.

The model assumes that `with_names` receives as many names as the
context has levels, as `hide` maintains. It does not model
`Scope.Names`, the other context fields, or `truncate`. This is a
specification proof about the model, not a refinement proof of
`context.ml`.

The executable conformance test "should agree with the innermost-first
scan below and above the index" binds 70 names, checks lookups after each
binding, after `with_names`, and after binding one more name past the
renamed context.
