# Decode the remaining JSON-RPC request fields together

The language server calls `Json_rpc.request` with a decoded JSON value.
A valid request used four separate searches of the same object. Keep the
first lookup for `jsonrpc` and collect `method`, `id` and `params` together
in a second tail-recursive traversal.

The first lookup enforces the existing field limit and checks for a
duplicate version. Its position matters. A duplicate version within the
budget rejects a request immediately. On an oversized object with duplicate
methods, the version lookup exhausts the field budget first. Only a valid
version after a complete bounded search permits the second traversal.

Check each recognized name by byte length and exact spelling. Other fields
remain ignored, including repeated extensions. Keep each seen value as an
OxCaml `or_null` until the whole request succeeds. The unseen marker is
distinct from an explicit `Json.Null` ID. This preserves the notification
distinction and avoids allocating option wrappers on invalid requests.
Reuse original JSON values so large numeric IDs retain their spelling.

[Paired measurements](../bench/history/2026_12_12_rpc_request/README.md)
include direct decoding, two fixed-reply workloads and oversized inputs.
Tests exercise escaped duplicate names, reordered fields, duplicate
extensions, absent and null IDs, and failure order at the budget.
The impact on full editor latency remains open.
