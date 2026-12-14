# Prove the tree store's bounded interning

[`tree.mli`](../../lib/tree/tree.mli) documents that a store interns at
most `capacity` nodes. Within its capacity it returns the same node for
structurally equal tokens and nodes, and past the capacity nodes are still
returned but not shared. [`tree.agda`](../../lib/tree/tree.agda) listed
hash consing and the bound as unmodeled.

`Interning` follows `intern` in [`tree.ml`](../../lib/tree/tree.ml). A
lookup by structural equality returns the cached node on a hit. On a miss
the candidate is added while the cache holds fewer than `capacity` nodes,
and the candidate is returned either way. A node appears through its
structural key and its identity. Hashing is abstracted.

* `bounded`: `cached_nodes` never exceeds the capacity.
* `hit`: a hit returns the cached node and leaves the cache alone.
* `persist`, `run-persist`: interning never forgets a cached node.
* `added`: a miss with room caches the candidate under its key.
* `shared`: once a node is cached, every later structurally equal node,
  after any other interning, is that node.

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (135 definitions). ag2o rejected a
mutation that caches without room. A new case in `tree_test.ml` builds six
tokens with a capacity of three and builds them again. It requires exactly
the first three to be shared and the cache to stay at three.
