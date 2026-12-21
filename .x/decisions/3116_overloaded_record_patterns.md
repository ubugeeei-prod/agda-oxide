# 3116. Resolve a record pattern among data constructors

For a pattern binder whose type is still flexible, remove only
constructors known to belong to completed non-record datatypes.
Charge for each candidate. Retain incomplete datatypes, distinct
records and non-eta records. Apply the existing eta, projection and
type checks to the sole remaining candidate.

Keep the choice local to pattern binders. Can the expected type of
the output tuple in the dependent map be established before resolving
its constructor? See the
[measurements](../bench/history/2026_12_21_overloaded_record_patterns/README.md).
