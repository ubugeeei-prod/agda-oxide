(* An application copies the module, which is then a module of its own: two
   applications at different places are different modules, as Agda names
   each copy afresh. *)
let apply_module ?namespace ?(new_section = false) e ctx token contents filtered
    arguments =
  let applied =
    Applied_modules.apply ~apply_arguments:Expression.apply_arguments ?namespace
      ~new_section e ctx token contents filtered arguments
  in
  if arguments = [] then applied
  else
    Scope.reidentify applied
      (Printf.sprintf "%s:%d" (Session.qualified e "_") token)

(* Agda's [NewModuleName] checks the module namespace before entering
   a section or applying a module, even if the new name is private. A
   path prefix introduced by a qualified import has no module identity. *)
let fresh_module ?(occurrence = false) e token =
  let name = Session.text e token in
  (match Scope.find_module e.Session.scope [ name ] with
  | Some previous when previous.identity <> "" ->
      Session.fail e token ("duplicate definition of module " ^ name)
  | _ -> ());
  match e.navigation with
  | None -> ()
  | Some m ->
      Resolutions.module_declared m ~occurrence
        ~qualified:(Session.qualified e name) token

let module_alias e ctx token ~opened ~name ~params ~(target : Parse.expr)
    ~directive =
  fresh_module ~occurrence:true e name;
  (* A plain alias is filtered by its directive. An opened alias names
     the full application and uses the directive on the opening. *)
  let target, arguments =
    match target.form with
    | Parse.Ident -> (target, [])
    | Parse.Raw_app (({ form = Parse.Ident; _ } as head) :: arguments) ->
        (head, arguments)
    | _ -> Session.fail e target.first "expected a module and its arguments"
  in
  match Session.opened_module e target with
  | Some contents ->
      let namespace = Session.text e name in
      let selected =
        if opened then contents
        else Imports.apply_directive e token contents directive
      in
      (* An alias copies its target as an application does, even with
         no arguments. *)
      let selected =
        if arguments = [] then Applied_modules.alias e token ~namespace selected
        else selected
      in
      let applied =
        match params with
        | [] -> apply_module ~namespace e ctx token contents selected arguments
        | _ ->
            (* The arguments of [M] may refer to this alias's own
               parameters, which its members take first. *)
            let mark = Term.meta_count e.core in
            let scope = e.scope and exports = e.exports in
            let declared = e.declared in
            let inner =
              Telescopes.bind_parameters ~generalize:true ~patterns:true e ctx
                params
            in
            let applied =
              apply_module ~namespace ~new_section:true e inner token contents
                selected arguments
            in
            (* An argument to the target can determine the type of one
               of the alias's own parameters. *)
            Metas.finish_declaration e mark;
            e.scope <- scope;
            e.exports <- exports;
            e.declared <- declared;
            Imports.retag ctx.level applied
      in
      let applied = Scope.name_module applied namespace in
      let path = [ namespace ] in
      let applied = Scope.reidentify applied (Session.qualified e namespace) in
      Imports.install_file e path applied;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports path applied;
      if opened then
        let public = directive.public_keywords <> [] in
        let selected = Imports.apply_directive e token applied directive in
        if params = [] && arguments = [] && public && ctx.level > 0 then
          Imports.reexport e token ~from:applied selected
        else Imports.merge_scope e token ~public selected
  | None ->
      Session.fail e target.first
        ("no module " ^ Parse.name_text e.tokens target ^ " in scope")

let import (e : Session.state) (ctx : Session.ctx) token ~import_start ~opened
    ~name ~arguments ~alias ~(directive : Parse.directive) =
  let public = directive.public_keywords <> [] in
  let module_name = Parse.name_text e.tokens name in
  let loaded = e.hooks.load e token ~warning_token:import_start module_name in
  Session.note_module_name e ~first:name.first ~last:name.last module_name;
  (match alias with
  | Some alias ->
      Session.note_module_name e ~first:alias ~last:alias module_name
  | None -> ());
  if arguments = [] then (
    let selected = Imports.apply_directive e token loaded directive in
    let bind path =
      Imports.bind_file e module_name path ~opened
        ~renamed:(directive.renaming <> []) ~exported:loaded selected
    in
    (match alias with
    | Some alias -> bind [ Session.text e alias ]
    (* For an unapplied import Parse.import starts the range at the
       module name exactly when an alias clause is present. The only
       such clause without a binding is [as _]. *)
    | None when import_start = name.first -> ()
    | None -> bind (Session.components e name));
    if opened then
      if public && ctx.level > 0 then
        Imports.reexport e token ~from:loaded selected
      else Imports.merge_scope e token ~public selected)
  else
    (* A file with parameters, given them where it is imported. What is
       opened, and what [as] names, is the file applied to the
       arguments; the file's own name is not bound. *)
    match (opened, alias) with
    | false, None ->
        Session.fail e token
          "an import with arguments needs open, or as and a name for the \
           applied module"
    | _, Some alias ->
        let namespace = Session.text e alias in
        let applied =
          apply_module ~namespace e ctx token loaded loaded arguments
        in
        Imports.bind_module e ~public:false namespace
          (if opened then applied
           else Imports.apply_directive e token applied directive);
        if opened then
          Imports.merge_scope e token ~public
            (Imports.apply_directive e token applied directive)
    | true, None ->
        Imports.merge_scope e token ~public
          (apply_module e ctx token loaded
             (Imports.apply_directive e token loaded directive)
             arguments)

let open_module e ctx token ~name ~arguments ~(directive : Parse.directive) =
  match Session.opened_module e name with
  | Some contents ->
      let public = directive.public_keywords <> [] in
      let opened =
        apply_module e ctx token contents
          (Imports.apply_directive e token contents directive)
          arguments
      in
      if arguments = [] && public && ctx.level > 0 then
        Imports.reexport e token ~from:contents opened
      else Imports.merge_scope e token ~public opened
  | None ->
      Session.fail e name.first
        ("no module " ^ Parse.name_text e.tokens name ^ " in scope")

(* The clause sees local names over all of its slots. Exported names take
   only the pattern variables and reconstruct their refined arguments. *)
let export_clause_module e ~outer original token contents =
  let rec unrefined count = function
    | _ when count = 0 -> true
    | true :: rest -> unrefined (count - 1) rest
    | _ -> false
  in
  if unrefined (original.Context.level - outer) original.bound then
    Imports.retag outer contents
  else
    let selected = ref (Context.truncate original outer) in
    let positions = ref (List.init outer (fun slot -> (slot, slot))) in
    let rename value =
      try
        Rename.rename e.Session.core (-1) !selected.Context.level original.level
          !positions value
      with Exit ->
        Session.unsupported e token
          "a named where module with a reordered dependent telescope"
    in
    (* A case tree may split an earlier argument last, allocating its
       fields after later binders that depend on them. Visit constructor
       arguments in source order and abstract each live slot only once. *)
    let seen = Array.make (original.level - outer) false in
    let bind_slot slot =
      if
        slot >= outer && slot < original.level
        && (not seen.(slot - outer))
        && Context.slot_bound original slot
      then (
        seen.(slot - outer) <- true;
        let binder = Context.slot_binder original slot in
        let current = !selected in
        let type_ =
          Eval.eval e.core current.Context.env
            (rename (Context.slot_type original slot))
        in
        (* This telescope becomes the public signature of the helper.
           Keep the same family calls as in the refined slot types. *)
        selected :=
          Context.bind ~quote:Eval.quote_signature e.core current
            binder.Term.name binder type_;
        positions := (slot, current.level) :: !positions)
    in
    let rec visit = function
      | [] -> ()
      | value :: rest -> (
          let value = Eval.force_operand e.Session.core value in
          Term.tick e.core;
          match value with
          | Term.VRigid (slot, []) ->
              bind_slot slot;
              visit rest
          | Term.VCon (_, fields) -> visit (List.rev_append fields rest)
          | _ -> visit rest)
    in
    for slot = outer to original.level - 1 do
      Term.tick e.core;
      if Context.slot_bound original slot then bind_slot slot
      else
        match Context.slot_value e.Session.core original slot with
        | Term.VCon (_, fields) -> visit (List.rev fields)
        | _ -> ()
    done;
    let selected = !selected in
    let arguments =
      List.init (original.level - outer) (fun offset ->
          rename (Context.slot_value e.Session.core original (outer + offset)))
    in
    let rec wrap count body =
      if count = 0 then body else wrap (count - 1) (Term.Bind body)
    in
    let rec entity = function
      | Session.Global ({ id; prefix; parameters; reexported = false } as entry)
        when prefix = original.level ->
          let original = Term.global e.core id in
          (match original.Term.definition with
          | Term.Function _ -> ()
          | _ ->
              Session.unsupported e token
                "a named where module exporting a non-function declaration \
                 with matching");
          let head, type_ = Session.global_reference e selected id outer in
          let body, type_ =
            List.fold_left
              (fun (head, type_) argument ->
                ( Term.App (head, argument),
                  Session.instantiate_pi e type_
                    (Session.eval e selected argument) ))
              (head, type_) arguments
          in
          let type_ = Context.close selected (Session.quote e selected type_) in
          let wrapper =
            Term.add_global e.core ~name:original.name ~type_
              ~type_value:(Eval.eval e.core [] type_)
              (Term.Function
                 {
                   Term.tree =
                     Some (wrap selected.Context.level (Term.Body body));
                   Term.constant = None;
                   Term.builtin = None;
                 })
          in
          Session.Global
            {
              entry with
              id = wrapper;
              prefix = outer;
              parameters = parameters + (selected.level - outer);
            }
      | Session.Notation notation ->
          Session.Notation
            { notation with Session.target = entity notation.Session.target }
      | Session.Erased_alias target -> Session.erase_alias (entity target)
      | other -> other
    in
    Imports.retag outer (Scope.map contents entity)
