@@ portable

type t
(** One worker's history for four-parameter field calls. Keep for one read-only
    evaluation scope. Two indices point into the same 32 entries. Keep no
    operand, closure environment or projected result. Discard the table on scope
    exit, rollback or a change of earlier rules. *)

val create : unit -> t

type event =
  | Bypass
  | Cold
  | Prepared
  | Rejected
  | Skipped
  | Invalidated
  | Hit
      (** Count only [Hit] as specialized work. The first visit reserves a slot.
          The second can prepare a plan. A rejected source can be retried when
          the solution counter changes. This counter never authorizes a hit. *)

val dispatch :
  t ->
  Term.t ->
  env:Term.operand list ->
  head:Term.term ->
  record:Term.value ->
  #(Term.value or_null * event)
(** Try the call [head record] with no surplus arguments at the entry to
    [Eval.eval_application]. The caller has already evaluated [record]. On
    [Null] run the ordinary application once with that same value. On [This] use
    the returned projection. Propagate resource failures.

    Only native direct field calls with four solved, consecutive variable slices
    qualify. Guard every solution body and ready slot before work. Execute live
    leaves right to left and project the current record. Variable closures still
    read their current captures. Two adjacent calls may share their depth
    checks. Only a current primitive on guarded rigid operands may skip level
    construction. Failed local guards continue at the original leaf without
    retrying an earlier one.

    A recent slot with physically identical syntax skips decoding the head and
    last slice. Recheck the current field, mode, solutions and ready prefix even
    on this path. Preparation walks at most 32 applications and 31 lambdas per
    input. Neither preparation nor a decline evaluates an operand. *)

val has_body_candidate : t -> bool
[@@zero_alloc]
(** After [Prepared], consult this hint until it becomes true. Then offer
    [instantiate] for the rest of this scope. The hint survives eviction. It
    selects an entry only. All live guards still apply. *)

val instantiate :
  t -> Term.t -> Term.closure -> Term.value -> Term.value or_null
(** Try a single closure application before entering the lambda. On [Null] use
    ordinary instantiation with the same closure and argument. A miss enters no
    frame and evaluates no operand. A hit owns the frame, including its depth
    check. Propagate exceptions without retrying. *)

val resume_body :
  t ->
  Term.t ->
  env:Term.operand list ->
  body:Term.term ->
  point:Term.value ->
  Term.value or_null
(** Try a projection of a path application after entering the lambda, before
    extending [env] with [point]. The caller owns that frame and any surplus
    arguments. On [Null], evaluate the original body once in the extended
    environment. Propagate exceptions without retrying.

    Requires an existing recent plan with adjacent variable calls. Check the
    current closures and captures, singleton levels, path selector and field. No
    operand is forced on a miss. Retain no tail or result. *)
