# Usage warning scan cost

[Decision 2189](../../../decisions/2189_warning_scan_cost.md)

Compared f7ec5ccd and 4e41dbc8 with OxCaml 5.4.0+ox, fresh processes,
one job, reference evaluation and default budget in ABBA order. The
quotation input uses the depth-three case in quotation_context_test.ml.
The other input is the logistic_regression.agda playground example.
Both versions returned identical counts of 7 and 114 definitions.

| Input | Version | Wall seconds | User seconds | Peak RSS bytes | Retired instructions |
| --- | --- | --- | --- | --- | --- |
| Quotation | Before | 0.02 / 0.02 | 0.01 / 0.01 | 17973248 / 17940480 | 174254388 / 174191885 |
| Quotation | After | 0.02 / 0.02 | 0.01 / 0.01 | 17940480 / 17924096 | 173448040 / 173302468 |
| Regression | Before | 0.11 / 0.13 | 0.10 / 0.12 | 21528576 / 21544960 | 1202402505 / 1205934628 |
| Regression | After | 0.11 / 0.11 | 0.10 / 0.10 | 21512192 / 21495808 | 1201694188 / 1202993402 |

No timing conclusion from two runs. With the original test budgets
both inputs change from exhaustion to acceptance. All 23 quotation cases
pass, including the depth-18 resource rejection. The import, checker
cache, pragma, warning and instance tests also pass.
