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

let not_in_scope (e : Session.state) (name : Parse.expr) =
  Session.fail e name.first
    ("no module " ^ Parse.name_text e.tokens name ^ " in scope")

(* Add [selected] to the scope. A public opening of the module [from] itself,
   given no arguments, exports members that keep the parameters of [ctx]. *)
let open_members e (ctx : Session.ctx) token ~public ~is_applied ~from selected
    =
  if public && (not is_applied) && ctx.level > 0 then
    Imports.reexport e token ~from selected
  else Imports.merge_scope e token ~public selected

(* Build a module in [ctx] extended with [params], which its members take
   first. Nothing that [build] declares stays in scope. *)
let with_parameters (e : Session.state) (ctx : Session.ctx) params build =
  let mark = Term.meta_count e.core in
  let { Session.scope; exports; declared; _ } = e in
  let inner =
    Telescopes.bind_parameters ~generalize:true ~patterns:true e ctx params
  in
  let contents = build inner in
  (* An argument to the target can determine the type of one
     of the module's own parameters. *)
  Metas.finish_declaration e mark;
  e.scope <- scope;
  e.exports <- exports;
  e.declared <- declared;
  Imports.retag ctx.level contents

(* [module N params = M arguments]. *)
let module_alias (e : Session.state) (ctx : Session.ctx) token ~opened ~name
    ~params ~(target : Parse.expr) ~(directive : Parse.directive) =
  fresh_module ~occurrence:true e name;
  let target, arguments =
    match target.form with
    | Ident -> (target, [])
    | Raw_app (({ form = Ident; _ } as head) :: arguments) -> (head, arguments)
    | _ -> Session.fail e target.first "expected a module and its arguments"
  in
  let contents =
    match Session.opened_module e target with
    | Some contents -> contents
    | None -> not_in_scope e target
  in
  let namespace = Session.text e name in
  (* A plain alias is filtered by its directive. An opened alias names
     the full application and uses the directive on the opening. *)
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
    if params = [] then
      apply_module ~namespace e ctx token contents selected arguments
    else
      (* The arguments may refer to the alias's own parameters. *)
      with_parameters e ctx params (fun inner ->
          apply_module ~namespace ~new_section:true e inner token contents
            selected arguments)
  in
  let applied =
    Scope.reidentify
      (Scope.name_module applied namespace)
      (Session.qualified e namespace)
  in
  Imports.install_file e [ namespace ] applied;
  if not e.private_ then
    e.exports <- Scope.add_module e.exports [ namespace ] applied;
  if opened then
    let public = directive.public_keywords <> [] in
    Imports.apply_directive e token applied directive
    |> open_members e ctx token ~public
         ~is_applied:(params <> [] || arguments <> [])
         ~from:applied

(* [import M], bound under its own name or [alias], and opened on request. *)
let import_file (e : Session.state) ctx token ~import_start ~opened
    ~(name : Parse.expr) ~module_name ~alias ~(directive : Parse.directive)
    loaded =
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
    let public = directive.public_keywords <> [] in
    open_members e ctx token ~public ~is_applied:false ~from:loaded selected

(* A file with parameters, given them where it is imported. What is
   opened, and what [as] names, is the file applied to the
   arguments; the file's own name is not bound. *)
let import_applied (e : Session.state) ctx token ~opened ~arguments ~alias
    ~(directive : Parse.directive) loaded =
  let select contents = Imports.apply_directive e token contents directive in
  let public = directive.public_keywords <> [] in
  match alias with
  | Some alias ->
      let namespace = Session.text e alias in
      let applied =
        apply_module ~namespace e ctx token loaded loaded arguments
      in
      Imports.bind_module e ~public:false namespace
        (if opened then applied else select applied);
      if opened then Imports.merge_scope e token ~public (select applied)
  | None when opened ->
      Imports.merge_scope e token ~public
        (apply_module e ctx token loaded (select loaded) arguments)
  | None ->
      Session.fail e token
        "an import with arguments needs open, or as and a name for the applied \
         module"

let import (e : Session.state) (ctx : Session.ctx) token ~import_start ~opened
    ~(name : Parse.expr) ~arguments ~alias ~directive =
  let module_name = Parse.name_text e.tokens name in
  let loaded = e.hooks.load e token ~warning_token:import_start module_name in
  Session.note_module_name e ~first:name.first ~last:name.last module_name;
  Option.iter
    (fun alias ->
      Session.note_module_name e ~first:alias ~last:alias module_name)
    alias;
  if arguments = [] then
    import_file e ctx token ~import_start ~opened ~name ~module_name ~alias
      ~directive loaded
  else import_applied e ctx token ~opened ~arguments ~alias ~directive loaded

let open_module e ctx token ~name ~arguments ~(directive : Parse.directive) =
  match Session.opened_module e name with
  | None -> not_in_scope e name
  | Some contents ->
      let selected = Imports.apply_directive e token contents directive in
      apply_module e ctx token contents selected arguments
      |> open_members e ctx token
           ~public:(directive.public_keywords <> [])
           ~is_applied:(arguments <> []) ~from:contents
