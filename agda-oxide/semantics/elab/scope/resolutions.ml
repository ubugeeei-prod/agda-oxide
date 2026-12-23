(* What the names of a checked source resolve to, recorded while it is checked
   for editor navigation. Elaboration reports each resolution through the
   state of the module it checks; only the root module's occurrences are kept,
   while declaration sites and builtin bindings are kept for every module.

   Recording never fails and never touches the checker's state or budget.
   Occurrences are bounded per check; past the bound they are dropped and the
   index says so. *)

(* Byte offsets and global ids spread over the buckets by themselves. *)
module Ints = Hashtbl.MakePortable (struct
  type t = int

  let equal = Int.equal
  let hash key = key land max_int
end)

type target =
  | Global of int
  | Constructors of int list
  | Local of local
  | Generalizable of int
  | Module of string  (** A qualified module name. *)
  | Sort of string
  | Literal of string * int  (** The builtin that types it, and its id. *)

(* A variable: what printing its type later needs, and nothing else of its
   context, so the recorder keeps little alive. *)
and local = {
  name : string;
  level : int;  (** The depth of the context it is used in. *)
  binders : Term.binder list;  (** The names its type is printed with. *)
  type_ : Term.value;
}

type t = {
  max_uses : int;
  max_sites : int;
  (* By the start byte of the occurrence: its length and its target. A later
     resolution of the same occurrence replaces an earlier one. *)
  uses : (int * target) Ints.t;
  sites : Navigation.site Ints.t;
  generalizable_sites : Navigation.site Ints.t;
  module_sites : (string, Navigation.site) Hashtbl.t;
  builtins : string list Ints.t;
  binders : unit Ints.t;  (** Start bytes of the root's binding tokens. *)
  mutable truncated : bool;
  mutable root : (Lex.t * string * string) option;
      (** The root module's tokens, name, and path. *)
}

(* One module being checked: where its declarations are, and the names that
   [Session.fresh] admitted before they are declared. *)
type module_ = {
  recorder : t;
  root_module : bool;
  path : string;
  tokens : Lex.t;
  pending : (string, int) Hashtbl.t;
}

let create ?(max_uses = 65_536) ?(max_sites = 262_144) () =
  {
    max_uses;
    max_sites;
    uses = Ints.create 4096;
    sites = Ints.create 256;
    generalizable_sites = Ints.create 8;
    module_sites = Hashtbl.create 16;
    builtins = Ints.create 64;
    binders = Ints.create 256;
    truncated = false;
    root = None;
  }

(* The declaration sites and builtin bindings recorded for checked imports,
   without the root's occurrences, kept with a checkpoint of those imports.
   A check that restores the checkpoint starts from a private copy, so its
   index locates imported declarations as a check of every import does. *)
type imported = {
  imported_sites : Navigation.site Ints.t;
  imported_generalizable_sites : Navigation.site Ints.t;
  imported_module_sites : (string, Navigation.site) Hashtbl.t;
  imported_builtins : string list Ints.t;
}

(* Taken before the root declares anything: the only root entry is its own
   module's site, which the restored check records again. *)
let imported recorder =
  let module_sites = Hashtbl.copy recorder.module_sites in
  Option.iter
    (fun (_, name, _) -> Hashtbl.remove module_sites name)
    recorder.root;
  {
    imported_sites = Ints.copy recorder.sites;
    imported_generalizable_sites = Ints.copy recorder.generalizable_sites;
    imported_module_sites = module_sites;
    imported_builtins = Ints.copy recorder.builtins;
  }

let restore ?max_uses ?max_sites imported =
  let recorder = create ?max_uses ?max_sites () in
  {
    recorder with
    sites = Ints.copy imported.imported_sites;
    generalizable_sites = Ints.copy imported.imported_generalizable_sites;
    module_sites = Hashtbl.copy imported.imported_module_sites;
    builtins = Ints.copy imported.imported_builtins;
  }

(* A private copy of a root module's recording, for a checkpoint between its
   declarations or for a check that continues from one with [tokens], whose
   source has the same bytes before the checkpoint. The root's declaration
   sites then address that source. *)
let fork m ~tokens =
  let recorder = m.recorder in
  let previous = Lex.source m.tokens and source = Lex.source tokens in
  let readdress (site : Navigation.site) =
    if site.source == previous then { site with source } else site
  in
  let sites table =
    let copy = Ints.copy table in
    Ints.filter_map_inplace (fun _ site -> Some (readdress site)) copy;
    copy
  in
  let module_sites = Hashtbl.copy recorder.module_sites in
  Hashtbl.filter_map_inplace (fun _ site -> Some (readdress site)) module_sites;
  let copy =
    {
      recorder with
      uses = Ints.copy recorder.uses;
      sites = sites recorder.sites;
      generalizable_sites = sites recorder.generalizable_sites;
      module_sites;
      builtins = Ints.copy recorder.builtins;
      binders = Ints.copy recorder.binders;
      root =
        Option.map (fun (_, name, path) -> (tokens, name, path)) recorder.root;
    }
  in
  { m with recorder = copy; tokens; pending = Hashtbl.copy m.pending }

let recorder m = m.recorder

let span tokens ~first ~last =
  let first = Lex.token tokens first and last = Lex.token tokens last in
  (first.#start, last.#start + last.#length - first.#start)

let is_space = function ' ' | '\t' | '\n' | '\r' -> true | _ -> false

(* A pragma is one token. The name it binds is its last word of that
   spelling, as in [{-# BUILTIN NATURAL Nat #-}]. *)
let name_span tokens token name =
  let start, length = span tokens ~first:token ~last:token in
  if Lex.kind tokens token <> Lex.Pragma || name = "" then (start, length)
  else
    let text = Lex.text tokens token in
    let size = String.length name in
    let rec search index =
      if index < 0 then (start, length)
      else if
        String.sub text index size = name
        && (index = 0 || is_space text.[index - 1])
        && (index + size = String.length text || is_space text.[index + size])
      then (start + index, size)
      else search (index - 1)
    in
    search (String.length text - size)

let site m ~module_name (start, length) =
  {
    Navigation.site_module = module_name;
    path = m.path;
    source = Lex.source m.tokens;
    site_start = start;
    site_length = length;
  }

let module_ recorder ~root ~path ~name ~header tokens =
  let m =
    { recorder; root_module = root; path; tokens; pending = Hashtbl.create 64 }
  in
  if root then recorder.root <- Some (tokens, name, path);
  let header =
    match header with
    | Some (first, last) ->
        let place = span tokens ~first ~last in
        (* The root's header names the module being checked. *)
        if root then
          Ints.replace recorder.uses (fst place) (snd place, Module name);
        place
    | None -> (0, 0)
  in
  if Hashtbl.length recorder.module_sites < recorder.max_sites then
    Hashtbl.replace recorder.module_sites name (site m ~module_name:name header);
  m

(* Elaboration can resolve one occurrence many times, as when it checks an
   expression again; an unchanged resolution is not stored again. *)
let same left right =
  match (left, right) with
  | Global left, Global right | Generalizable left, Generalizable right ->
      left = right
  | Local left, Local right ->
      left.type_ == right.type_
      && left.binders == right.binders
      && left.level = right.level
  | Module left, Module right | Sort left, Sort right -> String.equal left right
  | _ -> left == right

let add_use recorder (start, length) target =
  match Ints.find_opt recorder.uses start with
  | Some (known, previous) when known = length && same previous target -> ()
  | Some _ -> Ints.replace recorder.uses start (length, target)
  | None ->
      if Ints.length recorder.uses < recorder.max_uses then
        Ints.add recorder.uses start (length, target)
      else recorder.truncated <- true

let use m ~first ~last target =
  if m.root_module then add_use m.recorder (span m.tokens ~first ~last) target

let binder m token =
  if m.root_module then
    let recorder = m.recorder in
    if Ints.length recorder.binders < recorder.max_uses then
      Ints.replace recorder.binders (Lex.token m.tokens token).#start ()

let fresh m name token = Hashtbl.replace m.pending name token

(* A declared name gets its site from the token [fresh] saw for it. In the
   root module that token is also an occurrence of what it declares. *)
let declared m ~module_name name ids target =
  match Hashtbl.find_opt m.pending name with
  | None -> ()
  | Some token ->
      Hashtbl.remove m.pending name;
      let place = name_span m.tokens token name in
      let recorder = m.recorder in
      List.iter
        (fun id ->
          if Ints.length recorder.sites < recorder.max_sites then
            Ints.replace recorder.sites id (site m ~module_name place))
        ids;
      if m.root_module then add_use recorder place target

let generalizable m ~module_name name index =
  match Hashtbl.find_opt m.pending name with
  | None -> ()
  | Some token ->
      Hashtbl.remove m.pending name;
      let place = name_span m.tokens token name in
      Ints.replace m.recorder.generalizable_sites index
        (site m ~module_name place);
      if m.root_module then add_use m.recorder place (Generalizable index)

(* A module declared at [token]. A datatype or record declares its module at
   its own name, which stays an occurrence of the type. *)
let module_declared m ~occurrence ~qualified token =
  let place = span m.tokens ~first:token ~last:token in
  let recorder = m.recorder in
  if Hashtbl.length recorder.module_sites < recorder.max_sites then
    Hashtbl.replace recorder.module_sites qualified
      (site m ~module_name:qualified place);
  if occurrence && m.root_module then add_use recorder place (Module qualified)

let pragma_name m token name target =
  if m.root_module then
    add_use m.recorder (name_span m.tokens token name) target

let bound_builtin recorder builtin id =
  let previous =
    Option.value (Ints.find_opt recorder.builtins id) ~default:[]
  in
  if not (List.mem builtin previous) then
    Ints.replace recorder.builtins id (previous @ [ builtin ])

(* Report the token of each expected part from [token] on. [depth] counts the
   nested uses of the operator that are still open. *)
let rec scan_parts m ~first ~closing ~found token budget depth = function
  | [] -> ()
  | expected :: later as remaining -> (
      if token < Lex.count m.tokens && budget > 0 then
        let continue =
          scan_parts m ~first ~closing ~found (token + 1) (budget - 1)
        in
        match Lex.kind m.tokens token with
        | Lex.Name | Lex.Keyword ->
            let text = Lex.text m.tokens token in
            if depth = 0 && text = expected then (
              found token;
              continue 0 later)
            else if text = first then continue (depth + 1) remaining
            else if depth > 0 && text = closing then
              continue (depth - 1) remaining
            else continue depth remaining
        | _ -> continue depth remaining)

(* Mixfix parts after the first of an operator application, such as [then]
   and [else] after [if]. The tree keeps only the first part, so look for
   the others after it, skipping nested uses of the same operator. *)
let operator_parts m ~origin name =
  let origin_start = (Lex.token m.tokens origin).#start in
  match Ints.find_opt m.recorder.uses origin_start with
  | Some (_, target) when m.root_module -> (
      let parts =
        List.filter (fun part -> part <> "") (String.split_on_char '_' name)
      in
      match parts with
      | [] | [ _ ] -> ()
      | first :: rest ->
          let closing = List.nth parts (List.length parts - 1) in
          let found token =
            add_use m.recorder (span m.tokens ~first:token ~last:token) target
          in
          scan_parts m ~first ~closing ~found (origin + 1) 4096 0 rest)
  | Some _ | None -> ()

(* The tokens binding the variables used at [uses], ordered by start: for
   each, the nearest earlier recorded binder of the same spelling. When no
   binder of that spelling was recorded, as for a variable that a
   construct without recorded binders introduces, the nearest earlier name
   of that spelling that no resolution claims stands in. One pass over the
   root's tokens finds them all. *)
let binder_sites recorder (uses : (int * string) list) =
  let found = Ints.create 64 in
  (match recorder.root with
  | None -> ()
  | Some (tokens, module_name, path) ->
      let count = Lex.count tokens in
      let bound = Hashtbl.create 256 and unclaimed = Hashtbl.create 256 in
      let remember token =
        let position = Lex.token tokens token in
        let start = position.#start in
        if position.#kind = Lex.Name then
          if Ints.mem recorder.binders start then
            Hashtbl.replace bound (Lex.text tokens token) token
          else if not (Ints.mem recorder.uses start) then
            Hashtbl.replace unclaimed (Lex.text tokens token) token
      in
      let resolve (start, spelling) =
        let binder =
          match Hashtbl.find_opt bound spelling with
          | Some _ as binder -> binder
          | None -> Hashtbl.find_opt unclaimed spelling
        in
        Option.iter
          (fun binder ->
            let binder = Lex.token tokens binder in
            Ints.replace found start
              {
                Navigation.site_module = module_name;
                path;
                source = Lex.source tokens;
                site_start = binder.#start;
                site_length = binder.#length;
              })
          binder
      in
      let rec sweep token = function
        | [] -> ()
        | ((start, _) as use) :: rest as pending ->
            if token < count && (Lex.token tokens token).#start < start then (
              remember token;
              sweep (token + 1) pending)
            else (
              resolve use;
              sweep token rest)
      in
      sweep 0
        (List.sort (fun (left, _) (right, _) -> Int.compare left right) uses));
  found
