include Session_context

(* Scope access. *)

let components e (expr : Parse.expr) =
  let rec collect token =
    if token > expr.last then [] else text e token :: collect (token + 2)
  in
  collect expr.first

let qualifier e (expr : Parse.expr) =
  let rec follow scope token =
    if token >= expr.last then Some scope
    else
      match Scope.find_module scope [ text e token ] with
      | None -> None
      | Some nested -> follow nested (token + 2)
  in
  follow e.scope expr.first

(* The module a name stands for where it is opened or applied. Where several
   modules go by the name, it stands for none of them: Agda's
   AmbiguousModule. *)
let opened_module e (name : Parse.expr) =
  let path = components e name in
  match Scope.find_module e.scope path with
  | Some contents when contents.Scope.ambiguous ->
      fail e name.first
        ("ambiguous module name "
        ^ Parse.name_text e.tokens name
        ^ ": several modules go by this name")
  | Some contents ->
      let direct = Scope.direct contents in
      Option.iter (note_module e name) direct;
      direct
  | None -> None

let[@inline always] find_entry e (expr : Parse.expr) =
  if expr.first = expr.last then Scope.find e.scope (text e expr.first)
  else
    match qualifier e expr with
    | None -> None
    | Some scope -> Scope.find scope (text e expr.last)

let find_entity e expr =
  Option.map
    (fun (entry : entity Scope.entry) -> entry.entity)
    (find_entry e expr)

let entry_names (entry : entity Scope.entry) =
  match entry.quoted with
  | _ :: _ as names -> names
  | [] -> (
      match alias_target entry.entity with
      | Global { id; _ } -> [ Term.Defined_name id ]
      | Constructors uses ->
          List.map (fun use -> Term.Defined_name use.constructor) uses
      | _ -> [])

let merge_constructor_entries (left : entity Scope.entry)
    (right : entity Scope.entry) before after =
  let uses, quoted =
    if left.quoted = [] && right.quoted = [] then
      (before @ List.filter (fun use -> not (List.mem use before)) after, [])
    else
      let existing = entry_names left in
      let quoted =
        existing
        @ List.filter
            (fun name ->
              not
                (List.exists
                   (fun other -> Term.compare_names name other = 0)
                   existing))
            (entry_names right)
      in
      let use name =
        let id = Term.name_target name in
        match
          List.find_opt (fun use -> use.constructor = id) (before @ after)
        with
        | Some use -> use
        | None -> { constructor = id; fixed = None }
      in
      (List.map use quoted, quoted)
  in
  {
    Scope.entity = Constructors uses;
    fixity = Scope.merge_fixity left.fixity right.fixity;
    quoted;
  }

(* A numeric suffix belongs to the last identifier part of a mixfix name.
   ASCII and subscript digits are separate suffix forms. Cap the level before
   constructing its chain of level successors. *)
let max_sort_suffix = 1_000_000

let suffix_digit name index width =
  let byte = Char.code name.[index] in
  if width = 1 then if byte >= 0x30 && byte <= 0x39 then byte - 0x30 else -1
  else if
    index >= 2 && byte >= 0x80 && byte <= 0x89
    && name.[index - 1] = '\x82'
    && name.[index - 2] = '\xe2'
  then byte - 0x80
  else -1

let rec numeric_suffix name width index place level =
  let digit = if index < 0 then -1 else suffix_digit name index width in
  if digit < 0 then
    let after_base = index + 1 in
    if after_base = 0 || name.[after_base - 1] = '_' then None
    else
      let base = String.sub name 0 after_base in
      let base =
        if name.[String.length name - 1] = '_' then base ^ "_" else base
      in
      Some (base, level)
  else
    let overflow = max_sort_suffix + 1 in
    numeric_suffix name width (index - width)
      (Int.min overflow (place * 10))
      (Int.min overflow (level + (place * digit)))

type suffixed_sort = Suffixed_sort of universe * int | Ambiguous_sort

let suffixed_sort scope name =
  let last = String.length name - 1 in
  let last = if last >= 0 && name.[last] = '_' then last - 1 else last in
  if last < 1 then None
  else
    let width = if suffix_digit name last 1 >= 0 then 1 else 3 in
    if suffix_digit name last width < 0 then None
    else
      match numeric_suffix name width last 1 0 with
      | None -> None
      | Some (base, level) -> (
          let sort = function
            | Sort_name
                (( Set_name | Prop_name | Omega_name | Prop_omega_name
                 | Strict_name | Strict_omega_name ) as universe) ->
                Some universe
            | _ -> None
          in
          match Scope.find scope base with
          | None -> None
          | Some { entity = Ambiguous candidates; _ } -> (
              match List.filter_map sort candidates with
              | [] -> None
              | [ universe ] -> Some (Suffixed_sort (universe, level))
              | _ -> Some Ambiguous_sort)
          | Some entry ->
              Option.map
                (fun universe -> Suffixed_sort (universe, level))
                (sort entry.entity))

(* A name that more than one opened module brings stands for none of them,
   and using it is an error. *)
let ambiguous e token candidates =
  let names =
    List.filter_map
      (fun entity ->
        match alias_target entity with
        | Global { id; _ } | Constructors ({ constructor = id; _ } :: _) ->
            Some (Term.global e.core id).Term.name
        | _ -> None)
      candidates
  in
  fail e token
    ("ambiguous name: "
    ^
    match List.sort_uniq String.compare names with
    | [] | [ _ ] -> "more than one opening brings it"
    | names -> "it could be " ^ String.concat " or " names)

(* What a name stands for in a pattern. Only constructors and pattern
   synonyms count there: a name that is ambiguous between other things is a
   variable, and one that could be a constructor is that constructor. *)
let pattern_entity e token = function
  | Some (Ambiguous candidates) -> (
      match
        List.filter_map
          (fun entity ->
            match alias_target entity with
            | (Constructors _ | Synonym _) as target -> Some target
            | _ -> None)
          candidates
      with
      | [] -> None
      | [ found ] -> Some found
      | _ -> ambiguous e token candidates)
  | Some (Erased_alias entity) -> Some entity
  | found -> found

(* Whether a declared signature still waits for its definition. *)
let is_pending e id =
  List.exists (fun (other, _) -> Int.equal other id) e.pending

let pending_fixity e name =
  match Names.find_opt name e.fixities with
  | Some fixity -> fixity
  | None -> Mixfix.default_fixity

let mixfix_fixity associativity level =
  let associativity =
    match associativity with
    | Parse.Left -> Mixfix.Left
    | Parse.Right -> Mixfix.Right
    | Parse.Non -> Mixfix.Non
  in
  { Mixfix.associativity; level }

(* The fixities declared in one block, including its nested [private],
   [mutual], and similar blocks, over those of the enclosing blocks. As in
   Agda's [plusFixities], a name of the block takes at most one fixity
   declaration and at most one [syntax] declaration; one declaration may
   list a name twice. *)
let declared_fixities e initial (declarations : Parse.declaration list) =
  let fixed = Hashtbl.create 8 and notated = Hashtbl.create 8 in
  let once table token =
    let name = text e token in
    if Hashtbl.mem table name then
      fail e token ("multiple fixity or syntax declarations for " ^ name);
    Hashtbl.replace table name ()
  in
  let rec block initial declarations =
    List.fold_left
      (fun fixities (declaration : Parse.declaration) ->
        match declaration.decl with
        | Parse.Fixity { associativity; level; names } ->
            let fixity = mixfix_fixity associativity level in
            List.iter (once fixed)
              (List.sort_uniq
                 (fun left right -> String.compare (text e left) (text e right))
                 names);
            List.fold_left
              (fun fixities name -> Names.add (text e name) fixity fixities)
              fixities names
        | Parse.Syntax { name; _ } ->
            once notated name;
            fixities
        | Parse.Block (_, inner) -> block fixities inner
        | _ -> fixities)
      initial declarations
  in
  block initial declarations

let merge_synonyms added existing =
  if added == existing then added
  else
    added @ List.filter (fun synonym -> not (List.memq synonym added)) existing

let add_overloads (entry : entity Scope.entry) previous =
  match (entry.entity, previous) with
  | ( Constructors added,
      Some ({ Scope.entity = Constructors existing; _ } as other) ) ->
      merge_constructor_entries entry other added existing
  | Synonym added, Some { Scope.entity = Synonym existing; fixity; _ } ->
      {
        Scope.entity = Synonym (added @ existing);
        fixity = Scope.merge_fixity entry.fixity fixity;
        quoted = [];
      }
  | _ -> entry

let reflected_fixity (fixity : Mixfix.fixity) =
  let assoc =
    match fixity.associativity with
    | Mixfix.Left -> Term.Left_assoc
    | Mixfix.Right -> Term.Right_assoc
    | Mixfix.Non -> Term.Non_assoc
  in
  (assoc, fixity.level)

(* Keep the declared fixity with the definitions that the name stands for. *)
let record_fixity e entity fixity =
  let recorded = Some (reflected_fixity fixity) in
  let record id = (Term.global e.core id).Term.declared_fixity <- recorded in
  match entity with
  | Global { id; _ } -> record id
  | Constructors constructors ->
      List.iter (fun use -> record use.constructor) constructors
  | _ -> ()

(* Bind a declared name in the scope and, unless it is private, in the
   exports. Constructors and pattern synonyms join those that are there. *)
let publish e name (entry : entity Scope.entry) =
  match entry.entity with
  | Constructors _ | Synonym _ ->
      let previous = Scope.find e.scope name in
      let visible = add_overloads entry previous in
      e.scope <- Scope.add e.scope name visible;
      if not e.private_ then
        (* A public binding joins only the already exported overloads.
           Most declarations share the visible and exported binding. *)
        let published = Scope.find e.exports name in
        let entry =
          match (previous, published) with
          | Some left, Some right when left == right -> visible
          | _ -> add_overloads entry published
        in
        e.exports <- Scope.add e.exports name entry
  | _ ->
      e.scope <- Scope.add e.scope name entry;
      if not e.private_ then e.exports <- Scope.add e.exports name entry

let note_declared e m name entity =
  let module_name = e.qualifier in
  match (entity, navigation_target e entity) with
  | Generalizable index, _ ->
      Resolutions.generalizable m ~module_name name index
  | Global { id; _ }, Some target ->
      Resolutions.declared m ~module_name name [ id ] target
  | Constructors uses, Some target ->
      Resolutions.declared m ~module_name name
        (List.map (fun use -> use.constructor) uses)
        target
  | _ -> ()

(* Declare the notations that waited for this name. *)
let declare_delayed_syntax e name =
  if e.delayed_syntax <> [] then
    let ready, waiting =
      List.partition
        (fun delayed -> String.equal delayed.target name)
        e.delayed_syntax
    in
    if ready <> [] then (
      (* The notation is exported with its target. *)
      e.delayed_syntax <- waiting;
      List.iter (fun delayed -> e.hooks.syntax e delayed.declaration) ready)

let declare ?(hide = true) e name entity =
  let fixity = Names.find_opt name e.fixities in
  let entry =
    Scope.entry entity (Option.value ~default:Mixfix.default_fixity fixity)
  in
  Option.iter (record_fixity e entity) fixity;
  (match entity with
  | Global { id; prefix; _ }
    when prefix > 0 && not (Ids.mem e.session.module_parameters id) ->
      Ids.replace e.session.module_parameters id prefix
  | _ -> ());
  publish e name entry;
  if hide then e.defined <- name :: e.defined;
  e.declared <- Spellings.add name e.declared;
  Option.iter (fun m -> note_declared e m name entity) e.navigation;
  declare_delayed_syntax e name

(* The projection a field name projects with, if it still projects, and how
   many arguments it takes before the record value: a projection, or what
   applying a module made of one before its record value was given. *)
let projection_site e id =
  match Ids.find_opt e.session.fields id with
  | Some (record, _) ->
      Option.map
        (fun (info : Term.datatype) -> (id, info.Term.parameters))
        (datatype_of e record)
  | None -> Ids.find_opt e.session.field_origins id

(* How many parameters of a datatype's constructors the context supplies,
   as Agda's [getDefFreeVars] counts them: those of the innermost module that
   is open both where the datatype was declared and here. *)
let shared_parameters e ctx datatype =
  let rec innermost = function
    | [] -> 0
    | (section, level) :: outer ->
        if List.exists (fun (open_, _) -> open_ = section) e.sections then level
        else innermost outer
  in
  let declared =
    Option.value ~default:[] (Ids.find_opt e.session.datatype_sections datatype)
  in
  min (innermost declared) ctx.Context.level

let projection_origin e id = Option.map fst (projection_site e id)

(* A name that only fields share is an overloaded projection, as in Agda's
   scope checker: the candidates are told apart where the name is used. *)
let field_candidates e = function
  | Ambiguous candidates
    when List.for_all
           (fun entity ->
             match alias_target entity with
             | Global { id; _ } -> Ids.mem e.session.field_names id
             | _ -> false)
           candidates ->
      Some candidates
  | _ -> None

(* What a declaration gives a name to. *)
type naming = Definition | Constructor | Field | Pattern_synonym

(* A declaration cannot take a name that already stands for something where
   it is written, including names brought in by opening a module.
   Constructors, pattern synonyms, and fields can share a name with
   others of their kind. A let may shadow bindings from outside the let. *)
let fresh e token name naming =
  let found = Scope.find e.scope name in
  let shared =
    match (found, naming) with
    | Some { entity = Constructors _; _ }, Constructor -> true
    | Some { entity = Synonym _; _ }, Pattern_synonym -> true
    | Some { entity = Global { id; _ }; _ }, Field ->
        Ids.mem e.session.field_names id
    | Some { entity = Ambiguous _ as entity; _ }, Field ->
        Option.is_some (field_candidates e entity)
    | _ -> false
  in
  let taken =
    match found with
    | None -> (not e.shadowing) && Option.is_some (suffixed_sort e.scope name)
    | Some { entity = Notation _; _ } -> false
    | Some _ -> not e.shadowing
  in
  if (not shared) && (taken || Spellings.mem name e.declared) then
    fail e token ("duplicate definition of " ^ name);
  match e.navigation with
  | None -> ()
  | Some m -> Resolutions.fresh m name token

let qualified e name =
  if e.qualifier = "" then name else e.qualifier ^ "." ^ name

let named_entity e ctx (atom : Parse.expr) =
  match atom.form with
  | Parse.Ident when atom.first <> atom.last -> find_entity e atom
  | Parse.Ident ->
      let name = text e atom.first in
      if Context.lookup ctx name >= 0 then None
      else
        Option.map
          (fun (entry : entity Scope.entry) -> entry.entity)
          (Scope.find e.scope name)
  | _ -> None

(* The record fields that a name can project, in a clause head or after a
   dot. A name bound in the context, or declared again as a function, is not
   a field. An overloaded projection gives each projection it can stand
   for; the record type it projects from chooses among them. *)
let fields_of_entity e entity =
  let origin entity =
    match alias_target entity with
    | Global { id; _ } -> projection_origin e id
    | _ -> None
  in
  match Option.map alias_target entity with
  | Some (Global { id; _ }) when Ids.mem e.session.fields id -> [ id ]
  | Some entity -> (
      match (origin entity, field_candidates e entity) with
      (* A copy that still projects, as [Initial.⊥] after
         [open Init (Sets o)], is its original projection. *)
      | Some origin, _ -> [ origin ]
      | None, Some candidates ->
          List.fold_left
            (fun found candidate ->
              match origin candidate with
              | Some origin when not (List.mem origin found) -> origin :: found
              | _ -> found)
            [] candidates
          |> List.rev
      | None, None -> [])
  | None -> []

let fields_of e ctx atom = fields_of_entity e (named_entity e ctx atom)

(* An overloaded, reexported field may have been opened on the final
   module variable. Its explicit principal argument replaces that slot.
   Ordinary references still use the entire enclosing context. *)
let explicit_principal e = function
  | Global ({ id; prefix; _ } as use) as candidate -> (
      let site =
        match Ids.find_opt e.session.field_scoped id with
        | Some _ as site -> site
        | None when Ids.mem e.session.bound_copies id ->
            Ids.find_opt e.session.field_origins id
        | None -> None
      in
      match site with
      | Some (_, position)
        when prefix = position + 1
             && not (Ids.mem e.session.not_projection_like id) ->
          Global { use with prefix = position }
      | _ -> candidate)
  | candidate -> candidate

let field_of e ctx (atom : Parse.expr) =
  match named_entity e ctx atom with
  | Some entity -> (
      match alias_target entity with
      | Global { id; _ } when Ids.mem e.session.fields id -> Some (id, entity)
      | _ -> None)
  | None -> None

(* The candidates of an overloaded projection written after a dot. *)
let overloaded_field e ctx (atom : Parse.expr) =
  Option.bind (named_entity e ctx atom) (field_candidates e)

(* A name for what applying a module made of a record field. *)
let copied_field e ctx atom =
  match Option.map alias_target (named_entity e ctx atom) with
  | Some (Global { id; prefix; _ })
    when Ids.mem e.session.field_names id && not (Ids.mem e.session.fields id)
    ->
      Some (id, prefix)
  | _ -> None

(* The position includes the surrounding module's parameters. Read it
   from the closed telescope, before the context supplies its prefix. *)
let copied_field_visibility e id prefix =
  let rec principal position = function
    | Term.Pi (binder, _, _) when position = 0 -> binder.Term.visibility
    | Term.Pi (_, _, rest) ->
        Term.tick e.core;
        principal (position - 1) rest
    | _ -> Term.Explicit
  in
  match Ids.find_opt e.session.field_origins id with
  | Some (_, position) when position >= prefix ->
      principal position (Term.global e.core id).Term.type_
  | _ -> Term.Explicit
