# Read a type that shares its parts once per part

In `id id … zero`, the type inferred at each step is a function from the
previous type to itself. Its graph grows by one node per step and its tree
doubles. Three walks read the tree.

- `Session_types.type_of` read the sort of a domain and of an equal codomain
  separately. It now passes the last eight domains and their sorts on to the
  codomain, whose context extends the domain's. Entries match by identity.
- `Termination_terms.raw_references` follows a solved metavariable once in
  syntax but took one in a value for a possible call. It then failed to rule
  out any part of the type, and the exact walk read all of it. Both forms now
  follow the solution once.
- `Termination_mentions.completed_application` looked through at most 32
  arguments. Longer applications of a checked function were expanded in full.
  The look is linear, so the limit is gone.

Sharing `Pi` nodes in `mentioned_members` was tried for the last case. The
expanded type has a distinct node for each pair of step and binder level, all
with one hash, so the walk spent the checking budget and rejected a chain of
32 that used to pass. It was not kept.

`raw_references` still gives up after 256 solutions, which costs 5 s for a
chain of 512.

[Measurements](../bench/history/2026_12_23_shared_types/README.md).
