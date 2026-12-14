@@ portable

type price
type t
type decision = Continue | Stop | Compile of int iarray

val price : operations:int -> saving_per_hit:int -> setup:int -> price option
(** Incremental gain over the guarded interpreter, in one work unit. Include
    marginal setup only. Decline nonpositive gains or widths, oversized bodies
    and negative costs. *)

val create :
  initial:int ->
  limit:int ->
  budget:int ->
  fixed:int ->
  price option iarray ->
  t option
(** One worker's demand for a bounded batch. The first decision follows two
    [initial]-entry windows. Double the window on each deferral up to [limit].
    Require [1 <= initial <= limit] and a representable square of [limit]. The
    site and operation bounds are those of [Admission]. Return [None] for
    invalid parameters or no eligible price. *)

val record : t -> slot:int -> bool
[@@zero_alloc]
(** Count one guarded hit in original input order, including an unpriced slot.
    Ignore out-of-range indices. A true result freezes the counters. Call
    [decide] before the next hit. Misses have the same fallback and cost in both
    tiers and must not be recorded. *)

val decide : t -> remaining:int -> decision
(** Supply an upper bound on subsequent entries, excluding the one just
    observed. Forecast the lower count in the two equally sized windows, scaled
    down if [remaining] cannot cover one more window. Pay [fixed] once.
    [Compile] returns the chosen input indices. Both [Compile] and [Stop]
    permanently close the batch. Drop the counters on either result. Unfinished
    windows cannot trigger compilation. The caller owns all validity checks,
    publication, and fallback on compiler failure. *)

val window : t -> int
[@@zero_alloc]
(** Width of one half of the current observation. *)
