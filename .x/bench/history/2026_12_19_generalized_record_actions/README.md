# Actions over generalized records

[Protecting written record parameters](../../../decisions/2783_generalized_record_actions.md)
moves the rejection in Order.Base from line 191 to line 313.
The native instance suite passed 166 cases and the remaining nine
focused suites passed. Package counts are unchanged.

The [ABBA ABBA control](controls.tsv) compares the production code
of 9750d0f67 (A) with this change (B) on Cat.Univalent. Each of
eight fresh reference processes checked 287 definitions with one
job and default limits. Mean user time changed from 6.348 to
6.115 seconds. Maximum peak RSS rose from 401,555,456 to
402,341,888 bytes. The last pair ran under heavier concurrent load.
