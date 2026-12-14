@@ portable

type t
(** Versions owned by one read-only conversion inspection. Create a fresh owner
    for every inspection and discard it on both exits. Keep globals fixed. Never
    carry an owner across rollback, solving, or a change of the shared replay
    flag's identity. *)

val create : Term.t -> t

val read :
  t ->
  Term.t ->
  level:int ->
  left_level:Term.value ->
  right_level:Term.value ->
  left_family:Term.value ->
  right_family:Term.value ->
  (unit -> int) @ local ->
  bool
(** In the native evaluator's inspection of two unprojected transports with
    lambda families, compare the levels and then the families. The caller must
    still compare both faces and both bases in order. Never use this operation
    during a solving walk or a standalone read.

    A hit charges the completed comparison and returns [true]. On a miss invoke
    the ordinary prefix exactly once. Its return value is an upper bound on the
    absolute depth required, or [-1] to veto installation. Include the headroom
    of depth-sensitive syntax and capture checks, even when they do not call
    [Term.enter]. An underestimate is unsound. A successful read may leave a
    monotone replay request in its owning inspection. Veto observations with
    other effects required on a later visit. Exceptions propagate. A changed
    scope or solution state always invokes the ordinary prefix. *)

val capacity : int
val max_ticks : int
