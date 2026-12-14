@@ portable

type t
(** A per-compiler index. A declaration selects one candidate for a solved head
    and argument count. The compiler must check its semantic premises. *)

type rule = Neutral | Transport | Apply
type registration = Added | Duplicate | Out_of_range

val cubical : Term.t -> t
(** Register the currently bound PathP and primitive transport entries. *)

val create : unit -> t

val register : t -> head:int -> arguments:int -> rule -> registration
(** First declaration wins. Transport requires exactly four arguments. [Apply]
    has no global head and cannot be registered here. Registration is confined
    to the owner of the compiler. *)

val find : t -> head:int -> arguments:int -> rule option
[@@zero_alloc]
(** One directory read and at most one slot read. No scan or allocation. *)

val max_head : int
val max_arguments : int
