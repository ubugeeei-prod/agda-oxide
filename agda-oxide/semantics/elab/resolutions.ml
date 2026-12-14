(* What the names of a checked source resolve to, recorded while it is checked
   for editor navigation. Elaboration reports each resolution through the
   state of the module it checks; only the root module's occurrences are kept,
   while declaration sites and builtin bindings are kept for every module.

   Recording never fails and never touches the checker's state or budget.
   Occurrences are bounded per check; past the bound they are dropped and the
   index says so. *)

type target =
  | Global of int
  | Constructors of int list
  | Local of Context.t * int  (** A context and a de Bruijn index in it. *)
  | Generalizable of int
  | Module of string  (** A qualified module name. *)
  | Sort of string
  | Literal of string * int  (** The builtin that types it, and its id. *)

type t = {
  max_uses : int;
  max_sites : int;
  (* By the start byte of the occurrence: its length and its target. A later
     resolution of the same occurrence replaces an earlier one. *)
  uses : (int, int * target) Hashtbl.t;
  sites : (int, Navigation.site) Hashtbl.t;
  generalizable_sites : (int, Navigation.site) Hashtbl.t;
  module_sites : (string, Navigation.site) Hashtbl.t;
  builtins : (int, string list) Hashtbl.t;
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
    uses = Hashtbl.create 256;
    sites = Hashtbl.create 256;
    generalizable_sites = Hashtbl.create 8;
    module_sites = Hashtbl.create 16;
    builtins = Hashtbl.create 64;
    truncated = false;
    root = None;
  }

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
    | Some (first, last) -> span tokens ~first ~last
    | None -> (0, 0)
  in
  if Hashtbl.length recorder.module_sites < recorder.max_sites then
    Hashtbl.replace recorder.module_sites name (site m ~module_name:name header);
  m

let add_use recorder (start, length) target =
  if
    Hashtbl.mem recorder.uses start
    || Hashtbl.length recorder.uses < recorder.max_uses
  then Hashtbl.replace recorder.uses start (length, target)
  else recorder.truncated <- true

let use m ~first ~last target =
  if m.root_module then add_use m.recorder (span m.tokens ~first ~last) target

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
          if Hashtbl.length recorder.sites < recorder.max_sites then
            Hashtbl.replace recorder.sites id (site m ~module_name place))
        ids;
      if m.root_module then add_use recorder place target

let generalizable m ~module_name name index =
  match Hashtbl.find_opt m.pending name with
  | None -> ()
  | Some token ->
      Hashtbl.remove m.pending name;
      let place = name_span m.tokens token name in
      Hashtbl.replace m.recorder.generalizable_sites index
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
    Option.value (Hashtbl.find_opt recorder.builtins id) ~default:[]
  in
  if not (List.mem builtin previous) then
    Hashtbl.replace recorder.builtins id (previous @ [ builtin ])

(* Mixfix parts after the first of an operator application, such as [then]
   and [else] after [if]. The tree keeps only the first part, so look for
   the others after it, skipping nested uses of the same operator. *)
let operator_parts m ~origin name =
  let origin_start = (Lex.token m.tokens origin).#start in
  match Hashtbl.find_opt m.recorder.uses origin_start with
  | Some (_, target) when m.root_module -> (
      let parts =
        List.filter (fun part -> part <> "") (String.split_on_char '_' name)
      in
      match parts with
      | [] | [ _ ] -> ()
      | first :: rest ->
          let closing = List.nth parts (List.length parts - 1) in
          let count = Lex.count m.tokens in
          let rec scan token budget depth = function
            | [] -> ()
            | expected :: later as remaining ->
                if token < count && budget > 0 then
                  let kind = Lex.kind m.tokens token in
                  if kind = Lex.Name || kind = Lex.Keyword then
                    let text = Lex.text m.tokens token in
                    if depth = 0 && text = expected then (
                      add_use m.recorder
                        (span m.tokens ~first:token ~last:token)
                        target;
                      scan (token + 1) (budget - 1) 0 later)
                    else if text = first then
                      scan (token + 1) (budget - 1) (depth + 1) remaining
                    else if depth > 0 && text = closing then
                      scan (token + 1) (budget - 1) (depth - 1) remaining
                    else scan (token + 1) (budget - 1) depth remaining
                  else scan (token + 1) (budget - 1) depth remaining
          in
          scan (origin + 1) 4096 0 rest)
  | Some _ | None -> ()

(* The token binding a variable used at [token]: the nearest earlier name of
   the same spelling that no resolution claims. Binders are not recorded as
   occurrences, so this finds the innermost binder in source order. *)
let binder_site recorder token_start spelling =
  match recorder.root with
  | None -> None
  | Some (tokens, module_name, path) ->
      let count = Lex.count tokens in
      let rec find_token low high =
        if low >= high then low
        else
          let middle = low + ((high - low) / 2) in
          if (Lex.token tokens middle).#start < token_start then
            find_token (middle + 1) high
          else find_token low middle
      in
      let rec back token budget =
        if token < 0 || budget = 0 then None
        else
          let position = Lex.token tokens token in
          if
            position.#kind = Lex.Name
            && Lex.matches tokens token spelling
            && not (Hashtbl.mem recorder.uses position.#start)
          then
            Some
              {
                Navigation.site_module = module_name;
                path;
                source = Lex.source tokens;
                site_start = position.#start;
                site_length = position.#length;
              }
          else back (token - 1) (budget - 1)
      in
      back (find_token 0 count - 1) 65_536
