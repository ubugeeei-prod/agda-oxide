(* One declaration in a [primitive] block: its name and the type that the
   program gives it. The kernel operation is installed only after the
   complete dependent type has been checked. *)
type t = {
  state : Session.state;
  token : int;
  name : string;
  declared : Term.value;
}

let fail request message = Session.fail request.state request.token message

let builtin_id request role =
  match Session.builtin request.state role with
  | Some id -> id
  | None -> fail request ("primitive needs the " ^ role ^ " builtin")

let builtin request role = Term.Def (builtin_id request role)

(* A comparison returns constructors, so both must be bound. *)
let boolean request =
  ignore (builtin_id request "TRUE");
  ignore (builtin_id request "FALSE");
  builtin request "BOOL"

let has_type request id signature =
  Signature_terms.has_type request.state.core id signature

let install request signature operation =
  if not (Signature_terms.matches request.state.core request.declared signature)
  then fail request (request.name ^ " does not have the type of the primitive");
  Term.Primitive operation

(* The standard equality type and its constructor. *)
let identity request =
  let e = request.state and name = request.name in
  match (Session.builtin e "EQUALITY", Session.standard_equality e) with
  | None, _ -> fail request (name ^ " needs the EQUALITY builtin")
  | Some _, None -> fail request (name ^ " needs the standard equality type")
  | Some _, Some identity -> identity
