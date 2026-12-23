(* The order of [String.compare] on bytes, without calling into the runtime:
   names are short and usually differ early, so the call and the length reads
   around [memcmp] cost more than the comparison. Only the sign is meaningful. *)
let[@zero_alloc] rec first_difference (left : string) right length index =
  if index = length then String.length left - String.length right
  else
    let left_byte = String.unsafe_get left index
    and right_byte = String.unsafe_get right index in
    if Char.equal left_byte right_byte then
      first_difference left right length (index + 1)
    else Char.code left_byte - Char.code right_byte

let[@zero_alloc] compare_names (left : string) right =
  if left == right then 0
  else
    first_difference left right
      (Int.min (String.length left) (String.length right))
      0

module Names = Map.MakePortable (struct
  type t = string

  let compare = compare_names
end)

type 'a entry = {
  entity : 'a;
  fixity : Mixfix.fixity;
  quoted : Term.name list;
      (** Names from a module copy. An ordinary entry uses its entity. *)
}

let entry entity fixity = { entity; fixity; quoted = [] }

type telescope = {
  closed_type : Term.term;
      (** The ambient context and module parameters, ending in a sort. *)
  prefix : int;
  arity : int;
  sections : int list;
      (** The declaring section followed by its enclosing sections. *)
}

type 'a t = {
  names : 'a entry Names.t;
  modules : 'a t Names.t;
  imports : ('a t option * 'a t Names.t) option;
      (** At a prefix of qualified imports, retain the module itself and the
          independently imported branches. [modules] contains both for qualified
          lookup. Opening or copying uses only the module itself. *)
  parts : string list Names.t;
  module_name : string option;
  ambiguous : bool;
      (** Several modules go by this module's name, as when a renaming clashes
          with a kept module. A qualified name is looked up in all of them, but
          the module cannot be opened or applied. *)
  identity : string;
      (** The module's name, as Agda's [AbstractModule] names it: a module
          reached two ways is one module, and a copy made by an application is
          another. Empty where the module has no name of its own. *)
  telescope : telescope option;
}

(* A map with no bindings, made here: the library's own empty map is one
   shared value, which code that may run on any domain cannot use. *)
let no_names () = Names.of_list []

(* A function, so that no scope value is shared between domains. *)
let empty () =
  {
    names = no_names ();
    modules = no_names ();
    imports = None;
    parts = no_names ();
    module_name = None;
    ambiguous = false;
    identity = "";
    telescope = None;
  }

(* Index the name parts of an operator. *)
let index_parts parts name entry =
  match Mixfix.notation name entry.fixity with
  | None -> parts
  | Some notation ->
      Array.fold_left
        (fun parts part ->
          let existing = Option.value (Names.find_opt part parts) ~default:[] in
          if List.exists (String.equal name) existing then parts
          else Names.add part (name :: existing) parts)
        parts notation.parts

let add scope name entry =
  {
    scope with
    names = Names.add name entry scope.names;
    parts = index_parts scope.parts name entry;
  }

(* The operator index of [names] as adding them in increasing order to an
   empty scope builds it, so candidates keep the same order. *)
let index names =
  Names.fold
    (fun name entry parts -> index_parts parts name entry)
    names (no_names ())

(* The operators of [contents] added to [parts] in increasing order. The
   index can name bindings that were removed since. *)
let append_parts parts contents =
  let operators =
    Names.fold
      (fun _ names operators ->
        List.fold_left
          (fun operators name ->
            match Names.find_opt name contents.names with
            | Some entry -> Names.add name entry operators
            | None -> operators)
          operators names)
      contents.parts (no_names ())
  in
  Names.fold
    (fun name entry parts -> index_parts parts name entry)
    operators parts

(* [scope] with every name of [contents], which wins where both have one.
   Those names follow in increasing order with both entries. Joining the maps
   visits a small one against a large one instead of placing each name. *)
let append scope contents =
  let shared = ref [] in
  let names =
    Names.union
      (fun name before after ->
        shared := (name, before, after) :: !shared;
        Some after)
      scope.names contents.names
  in
  let by_name (left, _, _) (right, _, _) = compare_names left right in
  ( { scope with names; parts = append_parts scope.parts contents },
    List.sort by_name !shared )

(* Give a name that is already bound another entry. *)
let replace scope name entry =
  { scope with names = Names.add name entry scope.names }

(* The scope that adding the kept bindings in increasing order to an empty
   one builds, without comparing names to place them again. *)
let filter scope ~names:keep_name ~modules:keep_module =
  let names = Names.filter keep_name scope.names in
  {
    scope with
    names;
    modules = Names.filter keep_module scope.modules;
    parts = index names;
  }

(* Replace every binding: names in increasing order, then modules. [entry]
   keeps the fixity, so the operator index is rebuilt as [filter] does. *)
let rebind scope ~names:entry ~modules:contents =
  let names = Names.mapi entry scope.names in
  let modules = Names.mapi contents scope.modules in
  { scope with names; modules; parts = index names }

let name_module scope name = { scope with module_name = Some name }
let module_name scope ~default = Option.value scope.module_name ~default
let with_telescope scope telescope = { scope with telescope }
let find scope name = Names.find_opt name scope.names
let remove scope name = { scope with names = Names.remove name scope.names }

let rec find_module scope = function
  | [] -> Some scope
  | name :: rest -> (
      match Names.find_opt name scope.modules with
      | Some inner -> find_module inner rest
      | None -> None)

(* Bind a module at a possibly qualified path, keeping sibling modules that
   share a prefix. The final component replaces any earlier binding. *)
let rec add_module scope path contents =
  match path with
  | [] -> contents
  | [ name ] -> { scope with modules = Names.add name contents scope.modules }
  | name :: rest ->
      let inner =
        Option.value (Names.find_opt name scope.modules) ~default:(empty ())
      in
      {
        scope with
        modules = Names.add name (add_module inner rest contents) scope.modules;
      }

(* Name a module, as its declaration does. *)
let identify scope identity = { scope with identity }

(* Name a copy and the modules inside it after the module that copies them,
   as Agda's module application does. *)
let rec reidentify scope identity =
  {
    scope with
    identity;
    modules =
      Names.mapi
        (fun name inner -> reidentify inner (identity ^ "." ^ name))
        scope.modules;
  }

(* Two named modules that are not the same module. *)
let distinct left right =
  left.identity <> "" && right.identity <> ""
  && not (String.equal left.identity right.identity)

(* The union of two modules that go by one name. A name bound in both stays
   when [merge] makes one binding of the two, and is dropped otherwise:
   which of the two is meant could not be told. Where two different modules
   go by the name, it stands for neither: Agda's [AmbiguousModule]. *)
let rec union ~merge left right =
  let scope =
    Names.fold
      (fun name entry scope ->
        match Names.find_opt name scope.names with
        | None -> add scope name entry
        | Some existing -> (
            match merge existing entry with
            | Some merged -> add scope name merged
            | None -> remove scope name))
      right.names left
  in
  {
    scope with
    modules =
      Names.union
        (fun _ left right -> Some (union ~merge left right))
        scope.modules right.modules;
    ambiguous = scope.ambiguous || right.ambiguous || distinct left right;
    identity = (if scope.identity = "" then right.identity else scope.identity);
    telescope =
      (match scope.telescope with
      | Some _ as telescope -> telescope
      | None -> right.telescope);
  }

(* Bind a module beside one of the same name that is already there: a
   qualified name is then looked up in both. *)
let join_plain_module ~merge scope name contents =
  match Names.find_opt name scope.modules with
  | Some existing when existing != contents ->
      {
        scope with
        modules = Names.add name (union ~merge existing contents) scope.modules;
      }
  | _ -> { scope with modules = Names.add name contents scope.modules }

let fold_names scope initial action =
  Names.fold
    (fun name entry state -> action name entry state)
    scope.names initial

let fold_modules scope initial action =
  Names.fold
    (fun name contents state -> action name contents state)
    scope.modules initial

let map ?(telescope = Fun.id) scope action =
  let rec go scope =
    {
      scope with
      names =
        Names.map
          (fun entry -> { entry with entity = action entry.entity })
          scope.names;
      modules = Names.map go scope.modules;
      telescope = telescope scope.telescope;
    }
  in
  go scope

(* Operators currently in scope that contain [part]. Shadowed or removed names
   leave stale index entries, so every candidate is confirmed by lookup. *)
(* The fixity of a name that several constructors share. A declaration
   without a fixity says nothing. Declarations at one level merge, and lose
   their associativity when they disagree on it. Declarations at different
   levels leave the name with no usable fixity: [conflicting], which no
   precedence admits. *)
let conflicting = { Mixfix.associativity = Mixfix.Non; level = Float.nan }
let is_conflicting (fixity : Mixfix.fixity) = Float.is_nan fixity.level

let merge_fixity (left : Mixfix.fixity) (right : Mixfix.fixity) =
  if is_conflicting left || is_conflicting right then conflicting
  else if left = Mixfix.default_fixity then right
  else if right = Mixfix.default_fixity then left
  else if left.level <> right.level then conflicting
  else if left.associativity = right.associativity then left
  else { left with associativity = Mixfix.Non }

let notations ?(annotate = fun _ notation -> notation) scope part =
  match Names.find_opt part scope.parts with
  | None -> []
  | Some names ->
      List.filter_map
        (fun name ->
          match Names.find_opt name scope.names with
          | Some entry ->
              Option.map (annotate entry.entity)
                (Mixfix.notation name entry.fixity)
          | None -> None)
        names

(* Bind a module beside a different one of the same name, as an import
   directive does when a renaming clashes with a kept module: qualified
   names are looked up in both, and the name stands for no single module. *)
let clash_module ~merge scope name contents =
  match Names.find_opt name scope.modules with
  | Some existing when existing != contents ->
      {
        scope with
        modules =
          Names.add name
            { (union ~merge existing contents) with ambiguous = true }
            scope.modules;
      }
  | _ -> { scope with modules = Names.add name contents scope.modules }

let direct scope =
  match scope.imports with None -> Some scope | Some (original, _) -> original

(* A file imported below an existing module is not one of its exports.
   Preserve the two views independently, including when the shorter path
   is imported last. Only the branch along the new path needs updating. *)
let import_file ~merge scope path contents =
  let rec attach name child scope =
    match (Names.find_opt name scope.modules, child.imports) with
    | Some original, Some (None, children) ->
        (* An intermediate path alone does not make a real module ambiguous. *)
        add_module scope [ name ] (overlay original children)
    | _ -> clash_module ~merge scope name child
  and overlay original children =
    if Names.is_empty children then original
    else
      let combined = Names.fold attach children original in
      { combined with imports = Some (Some original, children) }
  in
  let rec install existing path =
    let scope, original, children =
      match existing with
      | None -> (empty (), None, no_names ())
      | Some ({ imports = Some (original, children); _ } as scope) ->
          (scope, original, children)
      | Some scope -> (scope, existing, no_names ())
    in
    match path with
    | [] -> overlay contents children
    | name :: rest ->
        let child = install (Names.find_opt name children) rest in
        let combined =
          match original with
          | None -> child
          | Some original ->
              Names.find name (attach name child original).modules
        in
        {
          scope with
          modules = Names.add name combined scope.modules;
          imports = Some (original, Names.add name child children);
        }
  in
  match path with
  | [] -> contents
  | name :: rest ->
      add_module scope [ name ]
        (install (Names.find_opt name scope.modules) rest)

let join_module ~merge scope name contents =
  match Names.find_opt name scope.modules with
  | Some { imports = Some (original, _); _ } ->
      let combined =
        match original with
        | None -> contents
        | Some original -> union ~merge original contents
      in
      import_file ~merge scope [ name ] combined
  | _ -> join_plain_module ~merge scope name contents
