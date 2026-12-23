@@ portable

module Rules = Rules
module Admission = Admission
module Residual = Residual
module Residual_sample = Residual_sample
module Demand = Demand
module Projection_inputs = Projection_inputs
module Glue = Glue
module Glue_opening = Glue_opening
module Glue_readback = Glue_readback
module Transport_bound = Transport_bound
module Transport_prefix = Transport_prefix
module Projected_family = Projected_family
module Path_calls = Path_calls
module Path_sources = Path_sources
module Partial_spines = Partial_spines
module Rigid_level = Rigid_level
module Rigid_maximum = Rigid_maximum

type t
(** A compiled full application of a solved meta observed during checking. The
    worker owns the rule index. A prepared operation contains only its own
    witnesses and operands. It never retains the index or a call result. *)

val prepare :
  ?slot_calls:bool ->
  Rules.t ->
  Term.t ->
  meta:int ->
  observed:Term.value option ->
  arity:int ->
  t option
(** The input site must apply the meta to all variables of the environment in
    descending de Bruijn order. Only a closed solution with exactly this many
    available binders and a supported application can match. With [slot_calls]
    enabled also accept [f (g x)] and similar right-nested applications of up to
    [Rules.max_arguments] functions, all read from live slots. *)

val interpret : t -> Term.t -> Term.operand list -> Term.value or_null
(** A miss leaves the state unchanged. A hit has the resource behavior of
    [Eval.eval_meta_slice] with an empty tail, including exhaustion. *)

val valid : t -> Term.t -> arity:int -> bool
[@@zero_alloc]
(** Batch guard. Supply the actual environment length. Recheck immediately
    before entry, with exclusive access to the checker until return. *)

val emit : t -> string
(** Emit one closed OxCaml function of checker, current environment and the
    associated immutable operand table. Embed it only behind [valid] at the
    original full-slice site. The caller owns compilation, code lifetime and the
    choice of trust policy. *)

val operands : t -> Term.term iarray
(** Pass this table to the function from [emit] for the same operation. *)

val rule : t -> Rules.rule
(** The admitted action, for choosing a measured cost profile. *)

(** Read an environment slot or evaluate a residual operand. The array is in
    argument order. For [Rules.Apply] the outer function slot is the site
    parameter and the remaining slots list the inner functions followed by the
    operand. Shared code executes these instructions right to left. *)
type input = private Variable of int | Evaluate of int

module Edge : sig
  type profile
  type producer = Read | Extend | Call
  type consumer = Identity | Capture | Other

  val create : limit:int -> t -> profile option
  (** Observe one unversioned slot plan for [f x] or [f (g x)]. Use one profile
      per site and worker, with [1 <= limit <= max_visits]. *)

  val record : profile -> Term.t -> Term.operand list -> bool
  [@@zero_alloc]
  (** Sample the live operands before evaluation. Count every attempt, including
      site misses and zero-tick applications. Return true only on the visit
      closing the window. Never force operands or run the plan. *)

  val select :
    profile ->
    windows:int ->
    saving_per_hit:int ->
    extra_per_miss:int ->
    setup:int ->
    (t * Admission.offer) option
  (** At a closed window, price one strict majority against the unversioned
      plan. An identity forwards a read or application. A capture can drop a
      read or pure neutral extension. Charge all other visits as misses and
      include recording in [setup]. Use [interpret] or [Batch] on the result. No
      observed value is embedded in the selected plan. *)

  val count : profile -> producer -> consumer -> int
  (** Eligible edges at entry. A producer can still fail before its consumer. *)

  val misses : profile -> int

  val repeated : profile -> int
  (** Nested pairs with physically identical function values. *)

  val max_visits : int
end

module Batch : sig
  type code =
    Term.t -> Term.operand list -> int -> Term.term iarray -> Term.value

  val emit : t iarray -> string option
  (** Emit an OxCaml expression of type [code iarray] in input order. Each
      distinct operand schedule and operation has one function. An empty batch
      or one larger than [max_sites] declines. *)

  val emit_selected :
    ?schedule_cost:(Rules.rule -> input iarray -> int) @ local ->
    limit:int ->
    fixed:int ->
    (t * Admission.offer option) iarray ->
    (int iarray * string) option
  (** Price the batch before emitting any functions. If provided, call
      [schedule_cost] once per distinct action, version and input sequence with
      positive offers. All slot versions use the [Rules.Apply] price. A negative
      price declines the batch. Charge each selected sequence just once, in the
      same units as site offers and [fixed]. Maximize net savings under [limit]
      and require a strict surplus over [fixed]. Without [schedule_cost], use
      [Admission.select] directly. Result slot [j] belongs to the input plan at
      index [Iarray.get sites j]. Install at the original sites only. Unselected
      sites retain ordinary evaluation. *)

  val run : t -> code -> Term.t -> Term.operand list -> Term.value or_null
  (** Pair a plan with code at the same index of its own compiled batch. Check
      this plan immediately before passing its head and operands to the shared
      function. A miss requests ordinary evaluation. *)

  val max_sites : int
end
