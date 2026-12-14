@@ portable

type price
type t
type decision = Continue | Stop | Compile of int iarray
type follow_up = private { slots : int iarray; tracker : t }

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
(** Count a guarded hit in this tracker's slot order. Include unpriced slots in
    the first observation. Ignore out-of-range indices. A true result freezes
    the counters. Call [decide] before the next hit. Misses have the same
    fallback and cost in both tiers and must not be recorded. *)

val decide : t -> remaining:int -> decision
(** Supply an upper bound on subsequent entries, excluding the one just
    observed. The first batch forecasts the lower count in the two equally sized
    windows for one more window. Scale down to [remaining] and round down. Pay
    [fixed] once. [Compile] returns indices in this tracker's input order. Both
    [Compile] and [Stop] permanently close this tracker. Unfinished windows
    cannot trigger compilation. The caller owns all validity checks,
    publication, and fallback on compiler failure. *)

val follow_up :
  t -> fixed:int -> windows:int -> price option iarray -> follow_up option
(** After successful publication of the first [Compile], optionally start one
    last observation. Supply marginal prices in the original order with the
    selected children active. Charge a new [fixed] fee. Only unselected,
    previously priced slots of unchanged width that fit the unused operation
    budget participate. A missing price drops that slot. The caller must check
    body identity and guards. Drop the original tracker on failure.

    Route only those remaining hits to [tracker] using dense indices. Map each
    index [j] back to the original input through [Iarray.get slots j]. Start
    with empty counters and the original initial width and limit. Forecast
    [windows] times the common count, scaling proportionately to at most [limit]
    and [remaining] entries before rounding down. One window preserves the first
    policy. Longer forecasts assume sustained demand.

    Consume the first selection even if the price count differs, [fixed] is
    negative, [windows] is nonpositive or no candidate qualifies. Return [None]
    in those cases and without an unconsumed first selection. *)

val window : t -> int
[@@zero_alloc]
(** Width of one half of the current observation. *)
