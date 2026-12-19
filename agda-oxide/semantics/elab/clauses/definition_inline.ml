(* The generated projection is not part of the owner's termination
   group. Only reuse calls to completed definitions outside that group.
   Keep the original field syntax so a named call stays a named call. *)
let completed (e : Session.state) owner id =
  let outside pending =
    not
      (List.exists
         (fun (other, _) ->
           Term.tick e.core;
           id = other)
         pending)
  in
  id >= 0 && id < owner && outside e.group && outside e.pending
  && Option.is_none (Session.projection_site e id)
  &&
  match Term.global e.core id with
  | {
   sealed = false;
   definition =
     ( Term.Function { tree = Some _; builtin = None; _ }
     | Term.Datatype { defined = true; _ } );
   _;
  } ->
      true
  | _ -> false

(* Inferred levels can be closed. In a polymorphic method the
   inferred arguments can also select variables of the field lambda.
   Check that each solution consumes exactly its context arguments. *)
let parameter core term =
  let rec body arity remaining = function
    | Term.Lam (_, inner) when remaining > 0 ->
        Term.tick core;
        body arity (remaining - 1) inner
    | Term.Var slot -> remaining = 0 && slot >= 0 && slot < arity
    | Term.Def id -> remaining = 0 && id = Term.level_zero
    | _ -> false
  in
  let rec head count = function
    | Term.App (fn, Term.Var _) ->
        Term.tick core;
        head (count + 1) fn
    | Term.Meta m -> (
        match core.Term.metas.(m).solution with
        | Some (Term.VLevel (_, [])) -> count = 0
        | Some (Term.VLam (_, cl)) when count > 0 ->
            body count (count - 1) cl.body
        | _ -> false)
    | Term.Var _ | Term.Lit _ -> count = 0
    | _ -> false
  in
  head 0 term

let field e owner term =
  let rec call = function
    | Term.App (fn, arg) ->
        Term.tick e.Session.core;
        parameter e.core arg && call fn
    | Term.Def id -> completed e owner id
    | _ -> false
  in
  let rec method_body = function
    | Term.Lam (_, body) ->
        Term.tick e.core;
        method_body body
    | term -> call term
  in
  parameter e.core term || method_body term
