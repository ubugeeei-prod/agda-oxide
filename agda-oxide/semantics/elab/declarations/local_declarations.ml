(* Declarations local to an expression or a clause, and the use around them:
   the body of a let, or the right-hand side of a clause. *)

(* How the elaborator treats the names and open types of declarations. *)
type mode = { shadowing : bool; defer_local_types : bool; where_prefix : int }

let mode (e : Session.state) =
  {
    shadowing = e.shadowing;
    defer_local_types = e.defer_local_types;
    where_prefix = e.where_prefix;
  }

let set_mode (e : Session.state) mode =
  e.shadowing <- mode.shadowing;
  e.defer_local_types <- mode.defer_local_types;
  e.where_prefix <- mode.where_prefix

(* A use of a local record can determine a projected function's
   arity. A use of a system can similarly determine a level before
   checking overlaps substitutes endpoints into its metavariable.
   Check the use once, early if a postponed declaration waits for it. *)
type 'a use = {
  check : Session.ctx -> 'a;
  around : mode;
  within : mode;
  mutable result : 'a option;
}

let check_early e use ctx =
  if Option.is_none use.result then (
    set_mode e use.around;
    use.result <- Some (use.check ctx);
    set_mode e use.within)

let result use ctx =
  match use.result with Some result -> result | None -> use.check ctx

type declarations =
  before_retry:(Session.ctx -> unit) option ->
  Session.state ->
  Session.ctx ->
  Parse.declaration list ->
  Session.ctx

let require_fresh_module (e : Session.state) ~defer_export token name =
  let is_deferred () =
    defer_export
    && List.exists (fun (_, found, _, _) -> found = Some name) e.clause_modules
  in
  if Scope.find_module e.scope [ name ] <> None || is_deferred () then
    Session.fail e token ("duplicate definition of module " ^ name)

let named_where ~(declarations : declarations) (e : Session.state) ~public
    ~defer_export ~outer (ctx : Session.ctx) (module_ : Parse.where_module)
    check =
  let token = module_.module_token in
  let name = Option.map (Session.text e) module_.module_name in
  Option.iter (require_fresh_module e ~defer_export token) name;
  (* An anonymous module exports its public contents directly, even from a
     private parent. Its contents exclude explicitly private names. *)
  let public = Option.is_none name || public in
  let around = mode e in
  let within =
    { shadowing = false; defer_local_types = true; where_prefix = ctx.level }
  in
  let use = { check; around; within; result = None } in
  set_mode e within;
  e.nesting <- e.nesting + 1;
  let result, contents =
    Enclosed_modules.check e ~outer ?qualifier:name ctx
      ~declarations:(fun () ->
        let before_retry = Some (check_early e use) in
        declarations ~before_retry e ctx module_.body)
      (fun inner _ ->
        set_mode e around;
        let result = result use inner in
        let contents =
          Declaration_modules.export_clause_module e ~outer ctx token e.exports
        in
        (result, contents))
  in
  e.nesting <- e.nesting - 1;
  if defer_export then
    e.clause_modules <- (token, name, contents, public) :: e.clause_modules
  else Imports.install_where e token name contents ~public;
  result

(* A let in an abstract signature is part of the public type. *)
let transparently (e : Session.state) check =
  if e.sealing = Session.Sealing_abstract && not e.unfolding.abstract then (
    e.sealing <- Session.Transparent;
    Fun.protect ~finally:(fun () -> e.sealing <- Session.Sealing_abstract) check)
  else check ()

(* Local definitions are lifted over the whole context and stay private.
   Those of a let shadow the names around them. Still check every clause and
   the pending signatures before returning. *)
let block ~(declarations : declarations) ~shadowing (e : Session.state)
    (ctx : Session.ctx) list check =
  let around = mode e in
  let within =
    {
      shadowing;
      defer_local_types = true;
      where_prefix = (if shadowing then 0 else ctx.level);
    }
  in
  let scope, exports = (e.scope, e.exports) in
  let pending, defined, declared = (e.pending, e.defined, e.declared) in
  let private_, let_outer = (e.private_, e.let_outer) in
  let scoped_instances = e.scoped_instances in
  set_mode e within;
  if shadowing then e.let_outer <- scope;
  e.pending <- [];
  e.defined <- [];
  e.declared <- Session.Spellings.of_list [];
  e.private_ <- true;
  e.nesting <- e.nesting + 1;
  (* An early use keeps the shadowing of the declarations. *)
  let use =
    { check; around = { around with shadowing }; within; result = None }
  in
  let inner =
    if shadowing then
      transparently e (fun () -> declarations ~before_retry:None e ctx list)
    else declarations ~before_retry:(Some (check_early e use)) e ctx list
  in
  Declaration_order.require_definitions e;
  set_mode e around;
  e.let_outer <- let_outer;
  let result = result use inner in
  e.nesting <- e.nesting - 1;
  e.scope <- scope;
  e.exports <- exports;
  e.pending <- pending;
  e.defined <- defined;
  e.declared <- declared;
  e.private_ <- private_;
  e.scoped_instances <- scoped_instances;
  result

(* A module telescope can hold a let of these declarations. *)
let require_telescope_declaration e (declaration : Parse.declaration) =
  let is_alias (member : Parse.declaration) =
    match member.decl with Parse.Module_alias _ -> true | _ -> false
  in
  match declaration.decl with
  | Parse.Open _ | Parse.Fixity _ | Parse.Signature _ | Parse.Clause _
  | Parse.Module_alias _ ->
      ()
  | Parse.Block (Parse.Private, members) when List.for_all is_alias members ->
      ()
  | _ ->
      Session.unsupported e declaration.token
        "this declaration in a module telescope"
