@@ portable

(** Apply a function to every item of a list on several domains. *)

exception Worker_failed of string
(** The function raised for some item. The text is that exception, printed. *)

val available : unit -> int
(** How many domains the runtime offers. *)

val map :
  ('a : immutable_data) ('b : immutable_data).
  ?max_workers:int -> ('a -> 'b) @ portable -> 'a list -> 'b list
(** [map f items] is [List.map f items], computed by up to [max_workers]
    domains, the calling one included. [max_workers] defaults to [available ()]
    and is never more than the number of items; with one worker nothing is
    spawned.

    [f] must be portable: the compiler checks that it shares no mutable state
    with the caller, so its applications cannot race. Items and results are
    immutable data and cross domains without being copied.

    Results are in the order of the items whatever order the applications finish
    in. If [f] raises, the remaining items are still processed and then
    [Worker_failed] is raised for the first failing item in list order.

    @raise Invalid_argument if [max_workers] is not positive. *)

val map_with :
  ('a : immutable_data) ('b : immutable_data) 's.
  ?max_workers:int ->
  init:(unit -> 's) @ portable ->
  ('s -> 'a -> 'b) @ portable ->
  'a list ->
  'b list
(** [map_with ~init f items] is [map] where every worker first makes a state
    with [init] and passes it to each of its applications of [f]. A state is
    used only by the domain that made it, so it may be mutable: a cache or a
    scratch buffer that the items of one worker share.

    An empty input returns immediately after validating [max_workers]. Which
    items share a state depends on scheduling, so a result must not depend on
    what the state held. With one worker there is one state. If [init] raises,
    the items that its worker claims fail with that exception. *)
