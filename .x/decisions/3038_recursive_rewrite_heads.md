# 3038. Retain indices in directly recursive rewrite heads

Agda excludes recursive definitions from projection inference.
For an unsealed checked function, look for a direct application
of the function in a clause body before rejecting an indexed
rewrite head as projection-like. Charge each visited node and cap
the walk at depth 32. Unrecognized bodies and deeper calls keep
the conservative test.

A recursive map now rewrites on a neutral argument. A wrong
reduct and a nondecreasing call still fail, as in Agda. A
nonrecursive control remains unsupported here and passes upstream.
Which other checked bodies can rule out projection inference? See the
[measurements](../bench/history/2026_12_21_recursive_rewrite_heads/README.md).
