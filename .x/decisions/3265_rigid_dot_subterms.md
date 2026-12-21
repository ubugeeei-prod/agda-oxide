# 3265. Recognize a complete rigid application in a forced index

When a checked index forces a constructor field to be a rigid
application, Agda's dot pattern retains the application. Follow
the same subterm rule on complete first-order spines. For example,
in a list with tail `each ys`, the whole tail is smaller than the
list. The application by itself supplies no decrease and gives no
descent to `ys`.

Remember up to sixteen heads in a branch. Require a checked function
outside the group, without copies, inlining or rewrite rules. Exclude
higher inductive refinements. Compare the full spine to depth 64.
Unknown inputs stay opaque. Keep ordinary termination matrices and
the existing constructor weights. Which other stability lemmas need
a forced application under a constructor? See the
[measurements](../bench/history/2026_12_21_rigid_dot_subterms/README.md).
