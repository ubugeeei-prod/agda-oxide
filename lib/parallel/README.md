# Parallel map

Apply a function to every item of a list on several domains and return the
results in the order of the items.

- `Parallel.map f items` is `List.map f items`, computed by up to
  `max_workers` domains, the calling one included. `max_workers` defaults to
  `Parallel.available ()`, the number of domains the runtime offers.
- `Parallel.map_with ~init f items` first gives every worker its own state
  from `init` and passes it to each of that worker's applications of `f`. A
  state is used by one domain only, so it may be mutable, such as a cache or
  scratch buffer. Which items share a state depends on scheduling, so a result
  must not depend on what the state held. `map` is `map_with` with a unit
  state. An empty list needs no worker state.

The functions must be portable. That is a mode the compiler checks: a portable
function shares no mutable state with its caller, so its applications cannot
race. Items and results must be immutable data, which crosses domains without
being copied. Nothing in this library is trusted to be free of races; the
checks are in the types of `map` and `map_with`.

Workers claim batches from an atomic counter and read their items from an
immutable array. Each item has one result slot with a single writer. Workers
publish outcomes to their slots and signal completion. The caller also
processes batches, so progress never depends on a spawn, then reads the slots
in input order after completion. Every item runs even if the function raises.
The first failure in input order is raised as `Worker_failed`. The serial path
has the same behavior.

Workers are domains started with `Multicore.spawn` from the compiler's bundled
`threads.posix` library. Their number is bounded by the input length and
`max_workers`. Batch size ranges from one to sixteen items. The input length
also bounds the arrays and the claim counter, including the final claim each
worker makes before stopping.

The [Agda model](parallel.agda) proves that results placed by index do not
depend on the order of arrival, range witnesses for claims, unique counter
values, disjoint batch intervals, that the batches cover every slot exactly
once, and that a per-worker state which no result depends on leaves the
results of the plain map. It assumes the atomic counter and publication
operations implement their runtime contracts, and it does not model domains.
Native tests check order, exactly-once processing, multi-domain execution, and
failure behavior.
