# 3484. Shadow constructors in bare let bindings

Graded Type Theory's `Graded.Has-box-cong.Equivalent.For-level`
uses `tm` for both a term kind and a local expression. At line 867
the binder was being checked as a refutable constructor pattern.

Use the same distinction as for [pattern synonyms](1176_let_pattern_synonyms.md).
A bare unqualified name gets a nonrecursive definition. Check its
right-hand side before installing the new binding. Keep applied
constructor heads on the pattern path with all field checks.
The regression uses the constructor in the definition and a natural
number in its body. The wrong result type and a successor pattern
still fail. Does the full module now finish within the default limits? See the
[measurements](../bench/history/2026_12_22_bare_let_constructors/README.md).
