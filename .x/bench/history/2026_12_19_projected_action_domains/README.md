# Check projected domains after inferring action indices

The [projection change](../../../decisions/2747_projected_action_domains.md) passes the 157 instance cases
and the 166 expression cases. No file is added to coverage here.

[Alternating reference runs](controls.tsv) on 49de5e015 (A)
and with the change (B) used one job and checked 61 definitions
of Logic.Omniscience. Mean user time rose from 3.955 to 4.045
seconds. Peak RSS was 174,768,128 and 174,047,232 bytes respectively.
Compilation and the package replay ran concurrently.
