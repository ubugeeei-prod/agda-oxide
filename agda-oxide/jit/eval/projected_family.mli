@@ portable

type t
(** One bounded profile per read-only inspection. It stores a single alternative
    containing five integers, with no retained operands. *)

val create : unit -> t

type result = Ordinary | Fused | Resumed

type relation_guard =
  Term.t ->
  deferred_left:bool ->
  #(Term.term * Term.operand list * Term.value or_null) ->
  body:Term.term ->
  env:Term.operand list ->
  fresh:Term.value ->
  receiver:#(int * Term.value) ->
  bool
(** Use [Unify.same_projected_relation_under] for all readers. The unboxed input
    describes the partner's body, environment and optional unbound point. [Null]
    means the partner is already open. The selected relation is [body] over
    [env] with [fresh] as capture one. A positive [receiver] index names the
    checked value in every unextended environment. Zero disables reuse. *)

val read :
  t ->
  Term.t ->
  fresh:Term.value ->
  left:Term.closure ->
  right:Term.closure ->
  relation:relation_guard @ local ->
  compare:(Term.value -> Term.value -> unit) @ local ->
  result
(** Replace the two openings in [Unify.unify_lambdas] and their immediate
    comparison. Only call during Inspect, with the original fresh value, the
    kernel relation guard and the ordinary comparison at the next binder level
    as [compare]. Keep globals and solutions fixed and the shared replay flag
    live. Discard the profile on both exits.

    [Ordinary] takes the ordinary right-then-left path. [Fused] discharges the
    datatype comparison on current inputs for its original step. [Resumed]
    materializes any deferred values and calls [compare] once in the original
    order. Do not retry after an exception. *)

type side = Left | Right

val select : left:Term.closure -> right:Term.closure -> side or_null
[@@zero_alloc]
(** A bounded syntax hint for active inspection scopes. Prefer the right
    candidate if both qualify. [Null] needs no profile. *)

val read_on :
  side ->
  t ->
  Term.t ->
  fresh:Term.value ->
  left:Term.closure ->
  right:Term.closure ->
  relation:relation_guard @ local ->
  compare:(Term.value -> Term.value -> unit) @ local ->
  result
(** Like [read], deferring the selected datatype opening on either side. [read]
    is [read_on Right]. Both directions share one training budget and version.
    Recheck the entire guard even on a stale selection. Ordinary openings still
    run right first. [deferred_left] specifies the order for the relation guard.
    [compare] receives left then right, including on [Resumed].

    For either entry the guarded body is [D u u (r.field) (λ x → body)]. The
    receiver and parameter are captured variables at indices [k] and [i] in the
    body, with [0 < k < i <= 32]. Skip intervening cells without observing them.
    A missing or suspended selected input takes the ordinary path. If the
    partner passes the same guard for this version, both openings can be
    deferred. Otherwise open the partner once before testing the relation. *)

val ready : t -> bool
[@@zero_alloc]
(** After [required] matching single-step comparisons in the first [window]
    eligible openings, freeze the version until the inspection ends. *)

val required : int
val window : int

(** Price this rule on the residual stream of lambda comparisons. *)
module Trial : sig
  type t

  val create : Admission.Residual.policy -> t
  (** Own a fresh trial for the current inspection. Replace it when an earlier
      rule becomes active. Never transfer observations to the replacement. *)

  val decision : t -> Admission.Residual.decision [@@zero_alloc]

  val skip : t -> unit
  [@@zero_alloc]
  (** Record one reached dispatch rejected by a cheap outer filter. Omit
      dispatches eliminated entirely by earlier rules. *)

  val read :
    t ->
    Term.t ->
    fresh:Term.value ->
    left:Term.closure ->
    right:Term.closure ->
    relation:relation_guard @ local ->
    compare:(Term.value -> Term.value -> unit) @ local ->
    result
  (** Call either [skip] or [read] once per reached dispatch. This has the guard
      and continuation requirements of [Projected_family.read]. Only [Fused]
      earns credit. [Drop] releases the version and calls the ordinary path. The
      caller can then detach this hook. *)
end

(** Collect history without an extra pass. Share the executed read between local
    pricing and the sample, including the training prefix. *)
module Sampled : sig
  type t

  type ticket = private #{
    probe : Admission.Residual.Sample.ticket;
    trial : Admission.Residual.ticket or_null;
    attempt : bool;
  }

  val create :
    Admission.Residual.Sample.t -> trial:Admission.Residual.policy option -> t
  (** One fresh profile per inspection and restart. Reuse the stream. [None]
      collects history with the rule withheld. [Some policy] also runs a normal
      local trial. After a drop, keep the bounded profile until this inspection
      ends so probes still see the suffix. *)

  val decision : t -> Admission.Residual.decision
  [@@zero_alloc]
  (** The local decision. A withheld rule starts in [Drop]. *)

  val enter : t -> ticket
  [@@zero_alloc]
  (** Reserve before any filter, including during a nested comparison. On a
      rejected filter or a false [attempt], run the ordinary path. No separate
      skip is required. *)

  val read :
    t ->
    ticket ->
    Term.t ->
    fresh:Term.value ->
    left:Term.closure ->
    right:Term.closure ->
    relation:relation_guard @ local ->
    compare:(Term.value -> Term.value -> unit) @ local ->
    result
  (** Use on the current ticket only, with the same guards and continuation as
      [Projected_family.read]. A direct fusion may inform both decisions but
      executes just once. Never replay a failure to collect a sample. *)
end

(** Ordered alternatives indexed by the receiver's environment slot. Each
    dispatch selects at most one profile in constant time. A direct fusion
    removes the opportunity from all later slots. *)
module Indexed : sig
  type history
  type t

  val slots : int

  val slot : Term.closure -> int or_null
  [@@zero_alloc]
  (** A cheap shape index in [0 .. slots-1]. No semantic guard is elided. *)

  val history : stride:int -> seed:int -> history option

  val start : history -> t
  (** Keep the history on one worker and start fresh profiles at each inspection
      and restart. Discard profiles at both exits. *)

  val skip : t -> unit
  [@@zero_alloc]
  (** Count a rejected outer filter once before the ordinary comparison. *)

  val read :
    t ->
    Term.t ->
    active:bool ->
    fresh:Term.value ->
    left:Term.closure ->
    right:Term.closure ->
    relation:relation_guard @ local ->
    compare:(Term.value -> Term.value -> unit) @ local ->
    result
  (** Call either [skip] or [read] per reached dispatch. Use the guards and
      continuation of [Projected_family.read]. An inactive alternative still
      trains its bounded profile and executes scheduled probes. *)

  val review_group :
    Admission.Residual.policy -> history -> Admission.Residual.Sample.report
  (** Review all slots as a single dispatch under the supplied group price. *)

  val review :
    Admission.Residual.policy ->
    history ->
    slot:int ->
    Admission.Residual.Sample.report
  (** Review a completed recording for one slot. Follow the lifecycle and
      comparability rules of [Admission.Residual.Sample.review]. *)
end
