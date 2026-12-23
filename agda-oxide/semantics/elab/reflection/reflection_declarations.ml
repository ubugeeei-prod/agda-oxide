(* The definitions that a metaprogram makes: Agda's [freshName], [declareDef],
   [declarePostulate] and [defineFun]. *)

module Values = Reflection_values
module Terms = Reflected_terms

let new_generation ~tactic : Tc_run.generation =
  {
    reserved = Hashtbl.create 4;
    definable = Hashtbl.create 4;
    told = [];
    dirty = false;
    scoped = [];
    next_key = 0;
    tactic;
    data = None;
  }

(* A reversible TC action cannot undo a new global. *)
let generating (r : Tc_run.t) what =
  if !(r.catching) > 0 then
    Session.unsupported r.e r.token (what ^ " inside catchTC or runSpeculative");
  Lazy.force r.generation

(* A name for a definition that is not declared yet. Agda's [freshName] and
   the names of [unquoteDecl] are names without a definition; agx reserves
   a global for each, which only a declaration of the metaprogram gives a
   type, and [name] refuses until then. *)
let reserve e spelling =
  Term.add_global e.Session.core
    ~name:(Session.qualified e spelling)
    ~type_:(Term.Def Term.erased)
    ~type_value:(Term.VDef (Term.erased, []))
    Term.Axiom

let spelling_of (r : Tc_run.t) id =
  Term.short_name (Term.global r.e.core id).Term.name

(* Agda's tcGetType looks up the name in the signature. A name
   reserved for an unquoteDecl or by freshName is absent until the
   declaration runs. The missing lookup is recoverable by catchTC. *)
let type_query_name (r : Tc_run.t) value =
  let id = Values.declared_or_reserved r value in
  if
    Lazy.is_val r.generation
    && Hashtbl.mem (Lazy.force r.generation).reserved id
  then raise (Tc_run.Failed ("Unbound name: " ^ spelling_of r id));
  Values.name r value

(* Instance search in a generated clause must see the other signatures
   of the same unquoteDecl, even before their clauses have been checked.
   Publish registered candidates at declaration and the rest at completion.
   A freshName has no source token and never enters the lexical scope. *)
let bind_name ~at_signature e ctx id token =
  if Session.Ids.mem e.Session.session.instance_registrations id = at_signature
  then
    Session.declare e (Session.text e token)
      (match (Term.global e.core id).Term.definition with
      | Term.Constructor _ -> Session.plain_constructors [ id ]
      | _ -> Session.global_entity id ctx.Context.level 0)

(* Give the reserved name [id] its type, closed over the calling context. *)
let publish (r : Tc_run.t) ~postulate ~visibility ~name_token id type_
    type_value ~metas:(first, limit) =
  let e = r.e and ctx = r.origin in
  let generation = Lazy.force r.generation in
  let token = Option.value name_token ~default:r.token in
  let global = Term.global e.core id in
  global.type_ <- type_;
  global.type_value <- type_value;
  if ctx.level > 0 then
    Session.Ids.replace e.session.module_parameters id ctx.level;
  if visibility = Term.Instance then (
    Instances.register ~prefix:ctx.level e token id;
    Option.iter (bind_name ~at_signature:true e ctx id) name_token);
  if e.root then e.session.definitions <- e.session.definitions + 1;
  generation.dirty <- true;
  Hashtbl.remove generation.reserved id;
  generation.told <- id :: generation.told;
  if not postulate then (
    global.definition <-
      Term.Function { tree = None; constant = None; builtin = None };
    Session.seal e id;
    Hashtbl.replace generation.definable id ();
    e.pending <- (id, token) :: e.pending;
    if limit > first then e.deferred <- (id, first, limit) :: e.deferred)

(* Agda's [declareDef] and [declarePostulate]: the reflected type is checked
   in the context the declaration runs in, as a written signature is. A
   declared function must then be defined by [defineFun]. The result declares
   the name. *)
let prepare_definition (r : Tc_run.t) ~postulate argument type_ =
  let e = r.e in
  let failed message = raise (Tc_run.Failed message) in
  match Values.view r argument with
  | Term.VCon (arg, [ info; name ]) when arg = r.kit.arg ->
      let info = Values.operand r info in
      let name = Values.operand r name in
      let visibility = Values.argument_info r info in
      let id = Values.declared_or_reserved r name in
      let spelling = spelling_of r id in
      let name_token =
        match Hashtbl.find_opt (Lazy.force r.generation).reserved id with
        | Some token -> token
        | None -> failed ("Multiple definitions of " ^ spelling ^ ".")
      in
      if visibility = Term.Instance && !(r.catching) > 0 then
        Session.unsupported e r.token
          "declareDef inside catchTC for an instance";
      if visibility = Term.Implicit then
        failed ("Cannot declare hidden function " ^ spelling);
      if postulate && Options.safe e.options then
        Session.fail e r.token
          ("Cannot postulate " ^ spelling ^ " with safe flag");
      let first = Term.meta_count e.core in
      let source, _ = Terms.type_of r r.origin type_ in
      Metas.finish_declaration ~defer:(not postulate) e first;
      let limit = Term.meta_count e.core in
      let closed = Context.close r.origin source in
      let type_value = Eval.eval e.core [] closed in
      fun () ->
        publish r ~postulate ~visibility ~name_token id closed type_value
          ~metas:(first, limit)
  | value -> Values.non_canonical r ~value "argument"

let declare_definition (r : Tc_run.t) ~postulate argument type_ =
  ignore (generating r (if postulate then "declarePostulate" else "declareDef"));
  prepare_definition r ~postulate argument type_ ()

(* Just as for written copatterns, the enclosing expression may fix
   implicit arguments in the signature. That matters once a reflection is
   withheld, because the clauses then need those arguments. Only the last operation of
   the last declaration may do this. A nested computation has its
   own continuation and never sees the enclosing expression. *)
let use_before_clauses (r : Tc_run.t) id (continuation : Tc_run.continuation) =
  let e = r.e in
  let generation = Lazy.force r.generation in
  match (continuation, generation.scoped, e.pending) with
  | Final_local use, [ (local, token) ], [ (pending, _) ]
    when local = id && pending = id && !(r.withheld) ->
      bind_name ~at_signature:false e r.origin id token;
      generation.scoped <- [];
      let generated = e.generated in
      e.generated <- Session.Generated.of_list [];
      Fun.protect
        ~finally:(fun () -> e.generated <- generated)
        (fun () ->
          use (Context.hide e.defined r.origin);
          (* The use can fix both ends of a quoted function. Check the
             patterns that are ready before replaying the field bodies. *)
          ignore (Metas.settle_constructors e))
  | _ -> ()

(* Check the body of [id] where its own relevance and quantity put it. *)
let within_body (r : Tc_run.t) id check =
  let e = r.e in
  let outer = e.irrelevant_body in
  if Session.Ids.mem e.session.irrelevant id then e.irrelevant_body <- true;
  Fun.protect
    ~finally:(fun () -> e.irrelevant_body <- outer)
    (fun () ->
      Session.erased_position e (Session.Ids.mem e.session.erased id) (fun () ->
          Definitions.checking_body e id check))

let is_projected ((_, fields), _) = fields <> []

(* Agda's [defineFun]: the clauses are checked as the written clauses of
   the function are, coverage and termination included. Only a function
   that the declaration may define, and that has no clauses yet, can be. *)
let define_function (r : Tc_run.t) name clauses continuation =
  let e = r.e in
  let generation = generating r "defineFun" in
  generation.dirty <- true;
  let id = Values.declared_or_reserved r name in
  let spelling = spelling_of r id in
  if Hashtbl.mem generation.reserved id then
    raise (Tc_run.Failed ("Missing declaration for " ^ spelling));
  if not (Hashtbl.mem generation.definable id && Session.is_pending e id) then
    Session.unsupported e r.token
      "defining a function that the declaration does not";
  if clauses = [] then
    Session.fail e r.token ("Missing definition for " ^ spelling);
  (* Reflected constructors have no record literal syntax. Termination
     needs this distinction after both elaborate to the same core term. *)
  let registrations = e.session.instance_registrations in
  if Session.Ids.find_opt registrations id = Some Session.Named_instance then
    Session.Ids.replace registrations id Session.Reflected_instance;
  let nodes = List.map (Terms.clause_node r generation) clauses in
  if List.for_all is_projected nodes then use_before_clauses r id continuation;
  within_body r id (fun () ->
      if List.exists is_projected nodes then
        List.map (fun (path, (node : Session.node)) -> (path, node.body)) nodes
        |> Generated_projections.define_projected r r.origin id spelling
      else
        (* A later bind in the tactic can still constrain the
           signature. The enclosing declaration owns these metas. *)
        Definitions.define_function ~defer_metas:generation.tactic e r.origin id
          r.token (List.map snd nodes));
  (* A tactic can immediately use the function in [unify], before its
     enclosing group is complete. Reject direct loops before evaluation.
     The ordinary group check still covers mutual calls. *)
  if generation.tactic && Options.termination_check e.options then
    Termination.check e [ (id, r.token) ]
