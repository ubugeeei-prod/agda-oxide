# Check dependent truncation proofs

HITs.Truncation.Properties exercises four distinct points where
the checker was making a choice too early.

* In decode-fun and P-linv a lambda argument can still be an eta
  record with instance fields. A numeral in the body may determine
  whether a function can take its next argument. In Cubical mode,
  postpone single unannotated explicit lambdas with a flexible
  domain and a numeral in an application until the domain settles.
  Keep the ordinary final check if the domain stays unknown. An
  anonymous binder can supply a competing instance too.
* To select an overloaded constructor, try the relevant instance
  blocking the index, just as for a projection. If another unsolved
  meta blocks the result, preserve the original candidates and
  operands for the normal retry. Require a known owner before
  accepting the constructor.
* In PathPIdTruncIso, path induction returns a function with hidden
  arguments. When an applied metavariable stands for the type of
  a polymorphic global operand, let the expected function type
  supply its hidden binders before checking that operand. The
  base case must still check at the inferred motive.
* In truncOfTruncIso the fields of two constructor branches are
  interleaved. Keep their order within each branch. Look past a
  field only on distinct constructors of the same type at the first
  difference. Stop at whole-value clauses and possible overlaps.
  For a leading named implicit variable written on one field,
  retain its pattern for telescope checking only if its spelling
  is absent from all fields that omit it.

[Evidence](../bench/history/2026_12_13_truncation/README.md)
includes missing fields, unreachable clauses with ill-typed bodies,
shadowed variables, wrong endpoints and competing instances.
Grouping alpha-renamed explicit patterns, hidden wildcards and
overlapping fields remains incomplete.
