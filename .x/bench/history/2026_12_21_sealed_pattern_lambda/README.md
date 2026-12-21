# Seal a pattern lambda with its nonterminating owner

An ordinary recursive pattern lambda still fails termination.
The private lambda of an explicitly nonterminating definition
is checked and then sealed. Malformed clauses, incomplete coverage
and reductions of the sealed definition still fail.

The [ABBA controls](controls.tsv) compare `c15d3820a` (gi232n)
with that release plus the helper and legacy spelling changes
(cs33). CS410 2014 Ex2Sol checked 60 definitions throughout.
Mean user time stayed at 0.01 s and peak RSS changed from
22,167,552 to 22,151,168 bytes. Ex4Sol originally stopped at
the pragma. The candidate checked all 93 definitions, increasing
peak RSS from 21,184,512 to 26,230,784 bytes. The different
outcomes preclude a speed comparison. The isolated build passed
lint and 259 cases. The combined build at `6d716f7ee` with the
local relation and callback changes also passed lint, 1,061
targeted cases and 30 module-system HIR checks.
