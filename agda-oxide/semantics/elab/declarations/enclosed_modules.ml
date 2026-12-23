(* Check the declarations of a module in a scope of their own. *)

(* A mutual group open outside a module or between two record fields stays
   open inside it. *)
let hold_open_group (e : Session.state) =
  if e.pending <> [] then e.positivity_hold <- e.positivity_hold + 1

(* The state that a module's declarations replace. *)
type enclosing = {
  scope : Session.entity Scope.t;
  exports : Session.entity Scope.t;
  pending : (int * int) list;
  qualifier : string;
  sections : (int * int) list;
  defined : string list;
  declared : Session.Spellings.t;
  private_ : bool;
  file_scope : bool;
  positivity_hold : int;
}

let enclosing (e : Session.state) =
  {
    scope = e.scope;
    exports = e.exports;
    pending = e.pending;
    qualifier = e.qualifier;
    sections = e.sections;
    defined = e.defined;
    declared = e.declared;
    private_ = e.private_;
    file_scope = e.file_scope;
    positivity_hold = e.positivity_hold;
  }

(* Abstract definitions are visible from submodules. *)
let set_qualifier (e : Session.state) qualifier =
  e.qualifier <- qualifier;
  if e.unfolding.abstract then Session.reveal e

let enter (e : Session.state) (ctx : Session.ctx) qualifier =
  hold_open_group e;
  e.file_scope <- false;
  e.exports <- Scope.empty ();
  e.pending <- [];
  e.defined <- [];
  e.declared <- Session.Spellings.of_list [];
  e.private_ <- false;
  let section = e.session.section_count + 1 in
  e.session.section_count <- section;
  e.sections <- (section, ctx.level) :: e.sections;
  Option.iter (fun name -> set_qualifier e (Session.qualified e name)) qualifier

let leave (e : Session.state) enclosing =
  e.positivity_hold <- enclosing.positivity_hold;
  e.scope <- enclosing.scope;
  e.exports <- enclosing.exports;
  e.pending <- enclosing.pending;
  e.sections <- enclosing.sections;
  if not (String.equal e.qualifier enclosing.qualifier) then
    set_qualifier e enclosing.qualifier;
  e.defined <- enclosing.defined;
  e.declared <- enclosing.declared;
  e.private_ <- enclosing.private_;
  e.file_scope <- enclosing.file_scope

(* The exports, seen from a context of [outer] slots. A named module is one
   module wherever it is reached. *)
let contents (e : Session.state) ~outer qualifier =
  let contents = Imports.retag outer e.exports in
  if Option.is_none qualifier then contents
  else (
    Hashtbl.replace e.session.module_sections e.qualifier e.sections;
    Scope.identify contents e.qualifier)

(* Run [declarations] inside a module whose parameters end [ctx]. Pass the
   context they leave and the module's contents to [finish] before leaving
   its scope. *)
let check (e : Session.state) ~outer ?qualifier ctx ~declarations finish =
  let enclosing = enclosing e in
  enter e ctx qualifier;
  let inner = declarations () in
  Declaration_order.require_definitions e;
  let result = finish inner (contents e ~outer qualifier) in
  leave e enclosing;
  result

(* A parameter written without a type, as [{e}], may get its type from
   the body: what the telescope leaves open since [mark] is due when the
   module ends. Return the key of the deferred metavariables. *)
let defer_parameters (e : Session.state) mark =
  Metas.finish_declaration ~defer:true e mark;
  let limit = Term.meta_count e.core in
  let key = -(mark + 2) in
  if limit > mark then e.deferred <- (key, mark, limit) :: e.deferred;
  key

(* A where module is lifted into the enclosing clause. Its application
   in the right-hand side can still determine a parameter's type. *)
let settle_parameters (e : Session.state) key =
  let own, others =
    List.partition (fun (other, _, _) -> other = key) e.deferred
  in
  e.deferred <- others;
  if own <> [] then
    Metas.finish_declaration ~defer:e.defer_local_types e
      (Term.meta_count e.core)
      ~also:(List.map (fun (_, first, last) -> (first, last)) own)

(* Bring a checked module into scope. One without a name is opened. *)
let install (e : Session.state) token name contents =
  match name with
  | None -> Imports.merge_scope e token ~public:(not e.private_) contents
  | Some (name : Parse.expr) ->
      let path = Session.components e name in
      let contents = Scope.name_module contents (Session.text e name.last) in
      Imports.install_file e path contents;
      if not e.private_ then
        e.exports <- Scope.add_module e.exports path contents
