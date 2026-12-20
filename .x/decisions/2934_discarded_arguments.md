# 2934. Discard local argument holes only on speculative rollback

A speculative branch may check an unknown argument at a concrete
datatype and then discard the entire trial. Identify the fresh pair
by its recorded scope, domain, source and token. Require that the
domain is solved with no remaining metas. Discard only its own term
obligation on rollback. Retain all checks on commits and escaping
values. The current escape check still rejects some discarded values
that Agda can ignore.

Inside catchTC a speculative nullary constructor can fail when
checked against an inferred hole. Preserve this failure without
exposing a withheld type or introducing any field holes. The two
colocated specifications passed double checking and ag2o. Lint and
1,446 focused cases passed, including rejected commits and escapes.

Can discarded results be handled more precisely while keeping all
observable terms scoped? See the
[measurements](../bench/history/2026_12_21_discarded_arguments/README.md).
