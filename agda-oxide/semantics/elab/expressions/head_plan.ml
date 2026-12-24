(* The operands of one application, as the planner records them. *)

(* How the binder of an operand restricts its use. *)
type usage =
  | Unrestricted
  | Erased
  | Flat
  | Irrelevant of { erased : bool; flat : bool }

let usage (binder : Term.binder) =
  match binder with
  | { irrelevant = true; erased; flat; _ } -> Irrelevant { erased; flat }
  | { flat = true; _ } -> Flat
  | { erased = false; _ } -> Unrestricted
  | { erased = true; _ } -> Erased

(* An operand has a term or waits for its domain. *)
type operand =
  | Ready of Term.term
  | Waiting of Operators.argument * Term.value * usage
      (** The written argument, its domain, and its usage. *)
  | Constrained of {
      argument : Operators.argument;
      domain : Term.value;
      placeholder : Term.value;  (** Stands for the operand in its result. *)
      erased : bool;
      flat : bool;
    }
  | Erased_instance of {
      token : int;  (** The call that omits the instance. *)
      binder : Term.binder;
      domain : Term.value;
      evidence : Term.term;  (** The metavariable to resolve. *)
    }

type prepared_operands =
  | End
  | Prepared of {
      operand : operand @@ global;
      mutable delayed : bool;
      mutable checked : Term.term or_null;
      rest : prepared_operands;
    }

(* The planner records operands in reverse order. Build the forward chain in
   the caller's region, where it lives across both checking phases. *)
let[@zero_alloc strict] rec prepare_operands reversed (prepared @ local)
    = exclave_
  match reversed with
  | [] -> prepared
  | operand :: rest ->
      prepare_operands rest
        (stack_
          Prepared { operand; delayed = false; checked = Null; rest = prepared })
