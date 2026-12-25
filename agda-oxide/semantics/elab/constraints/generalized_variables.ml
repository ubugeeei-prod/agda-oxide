module Terms = Generalized_terms
module Dependencies = Generalized_dependencies

(* Elaborate in the source a generalizable variable was declared in: its
   tokens, path, and scope. The state is copied for that; what the
   elaboration records in the copy is carried back, so that the obligations
   of the variable's type are settled like any other. *)
let in_source e (variable : Session.generalizable) run =
  let origin =
    {
      e with
      Session.tokens = variable.variable_tokens;
      Session.path = variable.Session.variable_path;
      Session.scope = variable.variable_scope;
      Session.constructor_obligations = [];
    }
  in
  let result = run origin in
  Metas.finish_constructor_scope origin;
  e.Session.obligations <- origin.Session.obligations;
  e.auxiliaries <- origin.auxiliaries;
  e.pending <- origin.pending;
  e.group <- origin.group;
  e.termination_captures <- origin.termination_captures;
  e.coinductive_faces <- origin.coinductive_faces;
  e.deferred <- origin.deferred;
  e.instance_obligations <- origin.instance_obligations;
  result

(* The shared tail identifies the declaration's actual slots. Reuse their
   current values, but look up names as they were at the declaration. *)
let captured_context ?(dependencies = []) e variable (ctx : Session.ctx) =
  let added = ctx.level - variable.Session.variable_level in
  if
    added < 0 || Context.drop added ctx.telescope != variable.variable_telescope
  then
    Session.unsupported e variable.variable_type.first
      "a generalizable variable from a different module context";
  let newer =
    match dependencies with
    | [] -> List.init added (fun _ -> "")
    | _ ->
        let names = Array.make added "" in
        List.iter
          (fun (slot, name) -> names.(ctx.level - 1 - slot) <- name)
          dependencies;
        Array.to_list names
  in
  Context.with_names ctx (newer @ variable.variable_names)

(* A level that the type leaves open, as in [Whatever : Set _], is
   generalized with the variable. *)
let generalize_level e (g : Session.generalization) mark name obligation =
  match Dependencies.open_level e g.outer mark obligation with
  | Some (meta, arity) when not (Dependencies.is_known g meta) ->
      let type_ = Term.VDef (Term.level_type, []) in
      let name = name ^ ".ℓ" in
      Session.keep_meta_type e meta ~level:g.outer.level ~arity type_;
      Session.Ids.replace e.session.meta_names meta name;
      g.created <- (meta, name, type_) :: g.created
  | _ -> ()

(* What the type [term] of a variable leaves open, made since [mark]. *)
let variable_parameters e (g : Session.generalization) mark name term =
  List.iter (generalize_level e g mark name) (List.rev e.Session.obligations);
  (* In [variable v : V _ _], insert the open parameters before
     [v] and before any independent variable encountered later. *)
  if Term.meta_count e.core > mark then
    Dependencies.inherit_dependencies e g.outer g name
      (Terms.open_metas e (Terms.zonk e g.outer term))

let variable_spelling aliases index variable =
  Option.value (List.assoc_opt index aliases) ~default:variable.Session.variable

(* Elaborate the type of a variable. The variables that it mentions are its
   own, so those of the signature are set aside. *)
let declared_type e (g : Session.generalization) name variable =
  let instances = g.instances and owner = g.owner in
  g.instances <- [];
  g.owner <- name;
  let term =
    in_source e variable (fun origin ->
        let captured = captured_context origin variable g.outer in
        fst (Expression.check_type origin captured variable.variable_type))
  in
  g.instances <- instances;
  g.owner <- owner;
  term

(* The type of a variable, once what it leaves open is settled or
   generalized.

   Settle only what the variable's type leaves. An implicit
   argument made earlier in the signature may be solved by this
   variable; expanding it first would solve the variable to a
   record of unrelated field metavariables. *)
let settled_type e (g : Session.generalization) name variable =
  let mark = Term.meta_count e.Session.core in
  let outer_obligations = e.obligations in
  e.obligations <- [];
  let term = declared_type e g name variable in
  (* Keep the open parameters of [x : D _] before settling its
     obligations. The record index may still unify with a written
     variable [c] in [T {c} x]. Eta expansion would replace [c]
     with independent field arguments and lose its binder name. *)
  variable_parameters e g mark name term;
  Metas.settle e;
  e.obligations <- e.obligations @ outer_obligations;
  Session.eval e g.outer term

let is_annotated (binder : Term.binder) =
  binder.erased || binder.irrelevant || binder.visibility = Term.Instance

(* A new metavariable for the variable, recorded in the signature. *)
let create e (g : Session.generalization) name binder type_ =
  Term.set_origin e.Session.core g.token;
  let meta =
    Session.eval e g.outer (Metas.typed_meta e g.outer g.token type_)
  in
  (match meta with
  | Term.VFlex (id, spine) ->
      Session.keep_meta_type e id ~level:g.outer.level
        ~arity:(List.length spine) type_;
      Session.Ids.replace e.session.meta_names id name;
      g.created <- (id, name, type_) :: g.created;
      if is_annotated binder then
        g.annotated_variables <- (id, binder) :: g.annotated_variables
  | _ -> raise (Term.Internal "a generalizable variable's metavariable"));
  meta

(* The metavariable that stands for a generalizable variable in the
   signature being elaborated. The variables its type mentions are made for
   it alone, and named after it. *)
let instance e index =
  match e.Session.generalizing with
  | None -> raise (Term.Internal "no signature is being generalized")
  | Some g -> (
      match
        List.find_opt
          (fun (other, _, _) -> Int.equal other index)
          g.Session.instances
      with
      | Some (_, meta, type_) -> (meta, type_)
      | None ->
          let variable = e.session.generalizables.(index) in
          let name =
            if g.owner = "" then
              variable_spelling g.telescope_aliases index variable
            else g.owner ^ "." ^ variable.Session.variable
          in
          let type_ = settled_type e g name variable in
          let meta = create e g name variable.variable_binder type_ in
          g.instances <- (index, meta, type_) :: g.instances;
          (meta, type_))

let instances e ctx tree =
  Generalized_names.generalized_tree e ctx tree []
  |> List.rev
  |> List.iter (fun (index, _) -> ignore (instance e index))
