# Pass anonymous records to local helpers across a single rewrite

After a record pattern, an anonymous definition can rebuild a record from
its fields. Rewriting a field proof changes the type of that proof, even
if the record type hides the dependency. A local with-function closing
over the rebuilt record then fails its telescope check.

For a single non-reflexive rewrite followed by local clauses that split
with `with`, give anonymous eta records their own auxiliary arguments.
Keep the named fields available at their rewritten types. Preserve the
kernel check for the complete generated telescope.

Agda and agda-oxide accept the nested Pack example and reject using
the proof at its old type. NonCumulative.Ascribed.Soundness.Pi now
checks 399 definitions, including the dependencies that failed in
broader trials. Applying this to every rewrite broke Completeness.Nat
and applying it to chains broke Soundness.Realizability. The two-step
version of the Pack example still needs separate handling.

See the [control measurements](../bench/history/2026_12_18_rewrite_record_arguments/README.md).
