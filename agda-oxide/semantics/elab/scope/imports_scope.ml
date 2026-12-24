(* The names of a module as they are seen from a context of [level] slots:
   what a definition took from the slots beyond it is now asked of whoever
   uses it, as parameters of the module. *)
let retag level scope =
  let rec entity = function
    | Session.Global ({ prefix; parameters; _ } as entry) when prefix > level ->
        Session.Global
          {
            entry with
            prefix = level;
            parameters = parameters + (prefix - level);
          }
    | Session.Notation notation ->
        Session.Notation
          { notation with Session.target = entity notation.Session.target }
    | Session.Erased_alias target -> Session.erase_alias (entity target)
    | Session.Constructors uses
      when List.exists
             (fun (use : Session.scoped_constructor) ->
               use.Session.fixed <> None)
             uses ->
        Session.Constructors
          (List.map
             (fun (use : Session.scoped_constructor) ->
               { use with Session.fixed = Option.map entity use.Session.fixed })
             uses)
    | other -> other
  in
  let telescope = function
    | Some ({ Scope.prefix; arity; _ } as telescope) when prefix > level ->
        Some { telescope with prefix = level; arity = arity + prefix - level }
    | telescope -> telescope
  in
  Scope.map ~telescope scope entity

(* Different fields of one name overload it, as Agda's scope checker keeps
   every field a name can stand for. Copies of one projection stay distinct
   here too; where the name is used, they count as one candidate. *)
let field_id e entity =
  match Session.alias_target entity with
  | Session.Global { id; _ }
    when Session.Ids.mem e.Session.session.field_names id ->
      Some id
  | _ -> None

let candidates = function
  | Session.Ambiguous entities -> entities
  | entity -> [ entity ]

let overloads_field e before after =
  match field_id e after with
  | None -> false
  | Some id ->
      List.for_all
        (fun candidate ->
          match field_id e candidate with
          | Some other -> other <> id
          | None -> false)
        (candidates before)

(* An entry for both of two entries of one name. *)
let combine (left : Session.entity Scope.entry)
    (right : Session.entity Scope.entry) entity =
  {
    Scope.entity;
    fixity = Scope.merge_fixity left.fixity right.fixity;
    quoted = [];
  }

(* An explicit fixity changes what quote reports, but cannot turn another
   opening of the same name into an ambiguous one. Module copies still
   have independent identities. *)
let same_quotation (left : Session.entity Scope.entry)
    (right : Session.entity Scope.entry) =
  left.quoted == right.quoted
  || List.equal
       (fun a b -> Term.compare_names a b = 0)
       (Session.entry_names left)
       (Session.entry_names right)

(* Constructors and pattern synonyms of one name can be combined. A
   definition is the same binding however the name was reached. Fields with
   different projections stay side by side as an overloaded projection, as
   Agda gathers the candidates of a qualified name from every module of that
   name. *)
let same_binding e (left : Session.entity Scope.entry)
    (right : Session.entity Scope.entry) =
  match (left.entity, right.entity) with
  | before, after when overloads_field e before after ->
      Some
        (combine left right (Session.Ambiguous (candidates before @ [ after ])))
  | Session.Global { id = left_id; _ }, Session.Global { id = right_id; _ }
    when left_id = right_id && same_quotation left right ->
      Some left
  | Session.Constructors existing, Session.Constructors added ->
      Some (Session.merge_constructor_entries left right existing added)
  | Session.Synonym existing, Session.Synonym added ->
      Some
        (combine left right
           (Session.Synonym (Session.merge_synonyms existing added)))
  | left_entity, right_entity
    when left_entity = right_entity && same_quotation left right ->
      Some left
  | _ -> None

(* Modules of one name stand side by side: [Reflects.recompute] is looked up
   in the module a file was imported as and in the module of the datatype
   that the file declares under the same name. *)
let bind_module e ~public name contents =
  e.Session.scope <-
    Scope.join_module ~merge:(same_binding e) e.scope name contents;
  if public then
    e.exports <-
      Scope.join_module ~merge:(same_binding e) e.exports name contents

let install_file e path contents =
  e.Session.scope <-
    Scope.import_file ~merge:(same_binding e) e.scope path contents

(* A qualified path can also contain a local module or another file.
   Replace it only while it points to this import's selected view. *)
let points_to e path view =
  List.iter (fun _ -> Term.tick e.Session.core) path;
  match Scope.find_module e.scope path with
  | Some bound ->
      Option.fold ~none:false
        ~some:(fun direct -> direct == view)
        (Scope.direct bound)
  | None -> false

(* Names re-exported from a module that was opened without its parameters
   keep those parameters, which are not parameters of the module that
   re-exports them. A module [from] that takes no parameters of its own any
   more, such as one applied to them, passes its submodules on as they are: what
   their definitions still take are the submodules' own parameters, as a
   record module's.

   The submodules of a module that the re-exporting one declares keep their
   telescopes: with [open Outer public] after [module Outer (a : A)],
   [module Inner] still takes [a] before its own parameters. *)
let foreign e ~(from : Session.entity Scope.t) scope =
  let rec entity = function
    | Session.Global ({ parameters; _ } as entry) when parameters > 0 ->
        Session.Global { entry with parameters = 0; reexported = true }
    | Session.Notation notation ->
        Session.Notation
          { notation with Session.target = entity notation.Session.target }
    | Session.Erased_alias target -> Session.erase_alias (entity target)
    | other -> other
  in
  let applied =
    Scope.fold_names from None
      (fun _ (entry : Session.entity Scope.entry) found ->
        match (entry.entity, found) with
        | ( Session.Global { parameters; reexported = false; _ },
            (None | Some true) ) ->
            Some (parameters = 0)
        | _ -> found)
  in
  if
    applied = Some true
    || applied = None
       && match from.telescope with Some { arity = 0; _ } -> true | _ -> false
  then
    Scope.rebind scope
      ~names:(fun _ (entry : Session.entity Scope.entry) ->
        { entry with entity = entity entry.entity })
      ~modules:(fun _ inner -> inner)
  else
    let declared_here =
      match from.telescope with
      | Some { sections = _ :: outer; _ } ->
          List.equal Int.equal outer (List.map fst e.Session.sections)
      | _ -> false
    in
    if declared_here then
      Scope.rebind scope
        ~names:(fun _ (entry : Session.entity Scope.entry) ->
          { entry with entity = entity entry.entity })
        ~modules:(fun _ (inner : Session.entity Scope.t) ->
          if Option.is_some inner.telescope then inner
          else Scope.map inner entity)
    else Scope.map scope entity

(* Whether two entries of one name are the same thing, or may stand side by
   side: a definition reached a second way is itself, constructors share a
   name with constructors, and fields with fields. *)
let compatible e (left : Session.entity) (right : Session.entity) =
  let field = function
    | Session.Global { id; _ } ->
        Session.Ids.mem e.Session.session.field_names id
    | _ -> false
  in
  match (left, right) with
  | Session.Global { id = left_id; _ }, Session.Global { id = right_id; _ } ->
      left_id = right_id || (field left && field right)
  | Session.Constructors _, Session.Constructors _
  | Session.Synonym _, Session.Synonym _
  | Session.Notation _, Session.Notation _ ->
      true
  | left, right -> left = right

(* Either side of a public opening may already group several projections.
   Keep this separate from [compatible]: overlay must retain every candidate
   instead of replacing the group with the latest field. *)
let compatible_export e left right =
  let fields entity =
    List.for_all
      (fun candidate -> Option.is_some (field_id e candidate))
      (candidates entity)
  in
  compatible e left right || (fields left && fields right)

(* Add the constructors or pattern synonyms of [added] to an ambiguous name.
   Agda's scope keeps every binding a name reaches, so with [ℕ.zero],
   [Fin.zero], and a field [zero] in scope, a pattern [zero] still sees both
   constructors. Another binding that is already a candidate is kept. *)
let join_candidate (added : Session.entity Scope.entry) candidates =
  match added.entity with
  | Session.Constructors uses ->
      List.map
        (function
          | Session.Constructors before as candidate ->
              let existing = { added with entity = candidate; quoted = [] } in
              (Session.merge_constructor_entries added existing uses before)
                .entity
          | candidate -> candidate)
        candidates
  | Session.Synonym synonyms ->
      List.map
        (function
          | Session.Synonym before ->
              Session.Synonym (Session.merge_synonyms synonyms before)
          | candidate -> candidate)
        candidates
  | _ -> candidates

(* Opening joins constructors and pattern synonyms with existing overloads.
   For other compatible entries the later binding is taken. Incompatible
   entries produce an ambiguous name, reported when the name is used unless
   it overloads a projection. *)
let overlay e (existing : Session.entity Scope.entry)
    (added : Session.entity Scope.entry) =
  let combine = combine added existing in
  match (existing.entity, added.entity) with
  | before, after when overloads_field e before after ->
      combine (Session.Ambiguous (candidates before @ [ after ]))
  | Session.Constructors before, Session.Constructors after ->
      Session.merge_constructor_entries added existing after before
  | Session.Synonym before, Session.Synonym after ->
      combine (Session.Synonym (Session.merge_synonyms after before))
  | before, after
    when compatible e before after && same_quotation existing added ->
      if existing.quoted == added.quoted then added
      else { added with quoted = existing.quoted }
  | Session.Ambiguous list, after when List.exists (compatible e after) list ->
      { existing with entity = Session.Ambiguous (join_candidate added list) }
  | before, after ->
      let combined =
        combine (Session.Ambiguous (candidates before @ candidates after))
      in
      (match (before, after) with
      | Session.Global _, Session.Global _
        when Scope.is_conflicting combined.fixity ->
          e.Session.infix_pairs <-
            {
              Session.combined;
              Session.earlier = existing;
              Session.later = added;
              Session.selections = Session.Ids.create 2;
            }
            :: e.infix_pairs
      | _ -> ());
      combined

(* The file's qualified view after one more import of it. *)
let qualified_view e previous ~opened ~renamed ~exported selected =
  match previous with
  | _ when opened -> exported
  | None -> selected
  | Some { Session.qualified_view; _ }
    when qualified_view == exported && not renamed ->
      exported
  | Some { Session.qualified_view; _ } ->
      Scope.union
        ~merge:(fun before after ->
          Term.tick e.Session.core;
          Some (overlay e before after))
        qualified_view selected

(* The paths that stood for the file's previous view and now stand for
   [view]. *)
let moved_paths e (previous : Session.file_aliases) view =
  if previous.qualified_view == view then previous.alias_paths
  else
    List.filter
      (fun path ->
        points_to e path previous.qualified_view
        &&
        (install_file e path view;
         true))
      previous.alias_paths

(* A plain import adds its selection to the file's qualified scope.
   Opening an import resets this scope to the original exports. Its
   directive affects only the names that become unqualified. *)
let bind_file e file path ~opened ~renamed ~exported selected =
  let bind contents =
    match path with
    | [ name ] -> bind_module e ~public:false name contents
    | _ -> install_file e path contents
  in
  if (not e.Session.file_scope) || e.nesting <> 0 then
    bind (if opened then exported else selected)
  else
    let previous = Session.Names.find_opt file e.file_aliases in
    let view = qualified_view e previous ~opened ~renamed ~exported selected in
    let moved =
      match previous with
      | None -> []
      | Some previous -> moved_paths e previous view
    in
    let alias_paths =
      if points_to e path view then moved
      else (
        bind view;
        if points_to e path view then path :: moved else moved)
    in
    e.file_aliases <-
      Session.Names.add file
        { Session.qualified_view = view; alias_paths }
        e.file_aliases

(* Bring the names in one by one, up to the first that the module already
   exports as something else. *)
let merge_until_duplicate e token (contents : Session.entity Scope.t) =
  let add scope name (entry : Session.entity Scope.entry) =
    Scope.add scope name
      (match Scope.find scope name with
      | Some existing -> overlay e existing entry
      | None -> entry)
  in
  Scope.fold_names contents ()
    (fun name (entry : Session.entity Scope.entry) () ->
      (match Scope.find e.Session.exports name with
      | Some existing
        when not (compatible_export e existing.entity entry.entity) ->
          Session.fail e token
            ("duplicate definition of " ^ name
           ^ ": the module already exports that name")
      | _ -> ());
      e.scope <- add e.scope name entry;
      e.exports <- add e.exports name entry)

(* Overlay the names that the scope or the exports had before, in increasing
   order and in the scope first, as [overlay] records what it combines. *)
let rec overlay_shared e in_scope exported =
  let overlaid scope (name, before, after) =
    let entry = overlay e before after in
    if entry == after then scope else Scope.replace scope name entry
  in
  match (in_scope, exported) with
  | [], [] -> ()
  | (name, _, _) :: _, ((other, _, _) as shared) :: rest
    when Scope.compare_names name other > 0 ->
      e.Session.exports <- overlaid e.Session.exports shared;
      overlay_shared e in_scope rest
  | shared :: rest, _ ->
      e.scope <- overlaid e.scope shared;
      overlay_shared e rest exported
  | [], shared :: rest ->
      e.exports <- overlaid e.exports shared;
      overlay_shared e [] rest

(* Bring the names of an opened module into scope. What is opened [public]
   becomes the module's own, so there a name that the module already exports
   as something else is declared twice. *)
let merge_names e token ~public (contents : Session.entity Scope.t) =
  let scope, in_scope = Scope.append e.Session.scope contents in
  if not public then (
    e.scope <- scope;
    overlay_shared e in_scope [])
  else
    let exports, exported = Scope.append e.exports contents in
    let is_compatible (_, (before : _ Scope.entry), (after : _ Scope.entry)) =
      compatible_export e before.entity after.entity
    in
    if List.for_all is_compatible exported then (
      e.scope <- scope;
      e.exports <- exports;
      overlay_shared e in_scope exported)
    else merge_until_duplicate e token contents

let merge_scope e token ~public contents =
  merge_names e token ~public contents;
  Scope.fold_modules contents () (fun name inner () ->
      bind_module e ~public name inner)

(* A re-export must not specialize an unrelated module's parameters.
   In the local scope the same submodule is still directly applicable,
   for example [open M public using (module R)] followed by [open R r]. *)
let reexport e token ~from contents =
  let exported = foreign e ~from contents in
  merge_names e token ~public:true exported;
  Scope.fold_modules contents () (fun name inner () ->
      bind_module e ~public:false name inner);
  Scope.fold_modules exported () (fun name inner () ->
      e.exports <-
        Scope.join_module ~merge:(same_binding e) e.exports name inner)

let install_where e token name contents ~public =
  match name with
  | None -> merge_scope e token ~public contents
  | Some name ->
      e.Session.scope <- Scope.add_module e.scope [ name ] contents;
      if public then e.exports <- Scope.add_module e.exports [ name ] contents
