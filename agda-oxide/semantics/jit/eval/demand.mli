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
    selected children active, or prior estimates for [Sampling.review]. Charge a
    new [fixed] fee. Only unselected, previously priced slots of unchanged width
    that fit the unused operation budget participate. A missing price drops that
    slot. The caller must check body identity and guards. Drop the original
    tracker on failure.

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

module Sampling : sig
  type scope = All | Pivotal
  type survey
  type review = Defer | Decline | Ready of int iarray | Measure of survey
  type action = Skip | Baseline_first | Active_first | Finish

  val review :
    t -> remaining:int -> scope:scope -> limit:int -> max_entries:int -> review
  (** Optional replacement for [decide] on a follow-up priced with prior
      per-body estimates. [Defer] keeps observing. On [Measure], withhold all
      code. [All] nominates all provisional winners. [Pivotal] nominates only
      those whose individual loss would leave the selected set unable to cover
      the fee. Keep the other estimates unchanged. Several small errors can
      still combine to overturn the decision. [Ready] returns the winning slots
      immediately if none need measurement.

      Require at most [limit] nominations, enough entries for three pairs each
      and a positive horizon after the finishing entry. [Decline] ends
      observation. First batches are ineligible and left unchanged. *)

  val next : survey -> slot:int -> action
  [@@zero_alloc]
  (** Call before every real guarded hit in the follow-up, including hits
      outside the provisional winners. Ignore invalid indices. After at most
      [max_entries] visits the next valid hit requests [Finish]. On a sampling
      request, supply exactly one [record] before proceeding. *)

  val record : survey -> baseline:int -> active:int -> spent:int -> unit
  [@@zero_alloc]
  (** Pass positive costs of interpreting the same guarded body with its
      children interpreted and with the first publication active, respectively.
      Include both intervals and all other sampling costs in [spent]. Use the
      price unit throughout. Isolate and bound both trials. On exhaustion,
      failed validation or unusable counters, discard the survey. Each pair
      estimates a proportional discount to the prior price. It cannot measure
      the speed of code that has yet to be generated. *)

  val finish : survey -> remaining:int -> int iarray option
  (** After [Finish], consume the survey. Discount each prior saving by the
      median of three active/baseline ratios capped at one, rounding down. A
      product overflow contributes zero. Charge all probes to the common fee.
      Subtract elapsed hits and cap by the new [remaining]. Return a subset of
      provisional winners in follow-up slot order. Incomplete surveys, invalid
      charges and repeat calls decline. *)
end
