# 3182. Check the standard library case tactic

Verify Tactic.Case including its generated clauses after checking
the constructor inquiry and branch goals in isolation. DecEq and
Show still require a non-data result from a speculative action.
How can its complete checked contents be preserved across rollback? See the
[measurements](../bench/history/2026_12_21_case_tactic/README.md).
