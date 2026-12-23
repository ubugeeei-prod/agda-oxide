module Deferred = Eval_deferred
module Limits = Eval_limits
module Operands = Eval_operands
module Readback = Eval_readback
module Build = Operands.Build

(* Both syntax and values may describe an applied record. Check the
   complete visible head and ordinary arguments without forcing them. *)
let applied_record st id arity =
  arity > 0 && id >= 0 && id < st.Term.global_count && id <> st.faces.path
  &&
  let global = st.globals.(id) in
  match global.Term.definition with
  | Term.Datatype data ->
      data.record && data.defined && (not global.sealed)
      && data.parameters = arity
  | _ -> false

let record_spine st id limit spine =
  let rec arguments n = function
    | Term.EApp _ :: rest when n < limit -> arguments (n + 1) rest
    | [] -> applied_record st id n
    | _ -> false
  in
  arguments 0 spine

let glue_domain st = function
  | Term.VDef
      ( head,
        [
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
          Term.EApp _;
        ] ) -> (
      head >= 0
      && head < st.Term.global_count
      && (not st.globals.(head).sealed)
      &&
      match st.globals.(head).definition with
      | Term.Primitive (Term.Kan (Term.Glue_type _, _)) -> true
      | _ -> false)
  | _ -> false

let line_arguments = 20

exception Unsupported

(* One attempt to rebuild a value over a fresh interval binder. Captures are
   newest first until the environment is reversed. Slot zero belongs to the
   interval. *)
type closing = {
  engine : Operands.engine;
  st : Term.t;
  size : int;
  captures : Build.t;
  nested : bool;
  max_depth : int;
  mutable remaining : int;
}

let binder = Term.explicit "i"
let max_environment = 40

(* Keep an independent value in the environment. Values nested in a function
   may repeat, so look for it among the newest eight captures. *)
let capture c value =
  let captures = c.captures in
  let rec find cells index left =
    match cells with
    | [] -> Build.capture captures value 1
    | cell :: rest ->
        if cell.Term.operand_raw == value then Term.Var index
        else if left = 1 then Build.capture captures value 1
        else find rest (index - 1) (left - 1)
  in
  if (not c.nested) || captures.count < 8 then Build.capture captures value 1
  else find captures.captured captures.count 8

(* The part of a closure's environment that its body and annotation read. *)
let live_environment p body env =
  if List.compare_length_with env max_environment <= 0 then env
  else
    (* Retain the prefix through the highest read. The Pi domain
       is already a value. Both open levels are scoped outside
       the binder, whereas the body has one additional variable. *)
    let mask =
      if Option.is_some p.Term.tactic then raise Unsupported;
      let slots = Limits.closure_slots body in
      match p.transport_levels with
      | Term.Open_levels (d, k) ->
          slots lor Limits.term_slots 0 d lor Limits.term_slots 0 k
      | Term.Unknown_levels | Term.Closed_levels _ -> slots
    in
    let rec prefix fuel mask cells =
      if mask = 0 then []
      else
        match cells with
        | x :: rest when fuel > 0 -> x :: prefix (fuel - 1) (mask lsr 1) rest
        | _ -> raise Unsupported
    in
    if mask < 0 then raise Unsupported;
    prefix max_environment mask env

(* Read a value back as a term under the fresh binder. Reopen only the parts
   that mention the fresh variable. *)
let rec close_value c depth value =
  if depth > c.max_depth || c.captures.count >= 64 || c.remaining = 0 then
    raise Unsupported;
  c.remaining <- c.remaining - 1;
  match value with
  | Term.VRigid (i, []) when i = c.size -> Term.Var 0
  | _ when Limits.component_fits c.engine c.st c.size value -> capture c value
  | Term.VDef (head, spine) -> close_call c depth head 0 spine
  | Term.VLam (p, { Term.env; body }) ->
      let env = live_environment p body env in
      close_closure c depth env (Term.Lam (p, body)) None
  | Term.VPi (p, domain, { Term.env; body }) ->
      let env = live_environment p body env in
      close_closure c depth env
        (Term.Pi (p, Term.Var (List.length env), body))
        (Some domain)
  | Term.VCon (id, fields) when List.compare_length_with fields 8 <= 0 ->
      List.fold_right
        (fun v f ->
          let v = Operands.force_operand c.st v in
          Term.App (f, close_value c (depth + 1) v))
        fields (Term.Con id)
  | _ -> raise Unsupported

(* Each wrapper binds one captured value. The oldest capture
   comes first in the application. A Pi binds its domain outside
   all the captures, leaving the original binder terms in scope. *)
and close_closure c depth env body domain =
  let f = List.fold_left (fun t _ -> Term.Lam (binder, t)) body env in
  let f =
    match domain with
    | None -> f
    | Some v -> Term.App (Term.Lam (binder, f), close_value c (depth + 1) v)
  in
  List.fold_right
    (fun x f ->
      Term.App (f, close_value c (depth + 1) (Operands.force_operand c.st x)))
    env f

and close_call c depth head n = function
  | [] -> Term.Def head
  | Term.EApp arg :: rest when n < line_arguments ->
      let fn = close_call c depth head (n + 1) rest in
      Term.App (fn, close_value c (depth + 1) (Operands.force_operand c.st arg))
  | _ -> raise Unsupported

(* Rebuild the part of a line that reads the fresh interval variable [size].
   Keep independent values in the environment so closing a line does
   not unfold their proofs. Use [ordinary] when the bounds do not suffice. *)
let close_component engine st size ordinary value =
  (* A dependent function can carry nested families with the same
     independent arguments. Give its closure more depth within the same
     visit and capture budgets. *)
  let nested = match value with Term.VLam _ -> true | _ -> false in
  let max_depth = if nested then 16 else 6 in
  let captures = Build.create () in
  let c = { engine; st; size; captures; nested; max_depth; remaining = 256 } in
  try
    let body = close_value c 0 value in
    Term.VLam (binder, { Term.env = Build.environment captures; body })
  with Unsupported -> ordinary value

let close_transport_line engine st size ordinary value =
  if Deferred.demand_enabled st then
    close_component engine st size ordinary value
  else ordinary value

let retained_lines st =
  st.Term.call_inference = Term.Lossy
  && st.operand_capture = None
  && not (Operands.rewriting_active st)

(* The same bounded abstraction works for the fields of a dependent pair
   and the result of a function. Preserve the original call on an independent
   subtree. Fall back to readback if a dependent call cannot be closed. *)
let close_dependent_line engine st size ordinary value =
  if retained_lines st then close_component engine st size ordinary value
  else close_transport_line engine st size ordinary value

(* Abstract the fresh point of a line once for all its components. *)
let abstract_line ?(quote = Readback.quote) (engine : Operands.engine) st size =
  let env = Operands.Identity_environment.make size in
  fun value ->
    Term.VLam
      ( Term.explicit "i",
        { Term.env; Term.body = quote engine st (size + 1) value } )

(* Transport one field of a record or constructor, whose type at the fresh
   point [size] is [arg]. *)
let transport_field (engine : Operands.engine) st id size face level arg field =
  Term.charge st size;
  let outer = Operands.Identity_environment.make size in
  let line value =
    Term.VLam
      ( Term.explicit "i",
        {
          Term.env = outer;
          Term.body = Readback.quote_line engine st (size + 1) value;
        } )
  in
  (* Quoting the field can unfold a whole partial equivalence or the
     family of a dependent pair before we need a single projection.
     Preserve independent parts even when the record is the domain
     of a function. The level still uses ordinary quotation. *)
  let argument =
    match arg with
    | Term.VDef (p, [ Term.EApp _; Term.EApp _; Term.EApp _; Term.EApp _ ])
      when p = st.faces.path && p >= 0 && p < st.global_count
           && not st.globals.(p).sealed ->
        close_transport_line engine st size line arg
    | (Term.VDef (head, spine) | Term.VPi (_, Term.VDef (head, spine), _))
      when record_spine st head line_arguments spine ->
        close_transport_line engine st size line arg
    | _ when glue_domain st arg -> close_transport_line engine st size line arg
    | _ -> line arg
  in
  engine.apply_global st id
    [ line level; argument; face; Operands.force_operand st field ]
