(* What kind of definition a global is, for navigation and highlighting. *)
let global_kind (session : Session.session) id =
  let global = Term.global session.Session.core id in
  if id = session.set_id then Navigation.Sort
  else if Session.Ids.mem session.macros id then Navigation.Macro
  else if
    Session.Ids.mem session.fields id || Session.Ids.mem session.field_names id
  then Navigation.Field
  else
    match global.Term.definition with
    | Term.Axiom -> Navigation.Postulate
    | Term.Function _ -> Navigation.Function
    | Term.Datatype info ->
        if info.Term.record then Navigation.Record else Navigation.Datatype
    | Term.Constructor _ -> Navigation.Constructor
    | Term.Primitive _ -> Navigation.Primitive

(* The kind of each recorded occurrence, without printing anything: what a
   highlighter needs after every check. A name is from the library when an
   embedded builtin module or the kernel declares it, and an occurrence is a
   declaration when it is the name's own site in the root module. *)
let highlights (session : Session.session) (recorder : Resolutions.t) =
  let root_path =
    match recorder.Resolutions.root with
    | Some (_, _, path) -> path
    | None -> ""
  in
  let library (site : Navigation.site option) =
    match site with
    | Some site -> Option.is_some (Navigation.builtin_module ~path:site.path)
    | None -> true
  in
  let declaration start (site : Navigation.site option) =
    match site with
    | Some site -> site.site_start = start && String.equal site.path root_path
    | None -> false
  in
  let global start id =
    let site = Resolutions.Ints.find_opt recorder.sites id in
    (global_kind session id, library site, declaration start site)
  in
  Resolutions.Ints.fold
    (fun start (length, target) highlights ->
      let kind, library, declaration =
        match target with
        | Resolutions.Global id -> global start id
        | Resolutions.Constructors (id :: _) -> global start id
        | Resolutions.Constructors [] -> (Navigation.Constructor, false, false)
        | Resolutions.Local _ -> (Navigation.Variable, false, false)
        | Resolutions.Generalizable index ->
            ( Navigation.Generalizable,
              false,
              declaration start
                (Resolutions.Ints.find_opt recorder.generalizable_sites index)
            )
        | Resolutions.Module name ->
            let site = Hashtbl.find_opt recorder.module_sites name in
            (Navigation.Module, library site, declaration start site)
        | Resolutions.Sort _ -> (Navigation.Sort, true, false)
        | Resolutions.Literal _ -> (Navigation.Literal, false, false)
      in
      {
        Navigation.offset = start;
        width = length;
        role = kind;
        library;
        declaration;
      }
      :: highlights)
    recorder.uses []
  |> List.sort (fun (left : Navigation.highlight) right ->
         Int.compare left.offset right.offset)

(* {1 The index}

   The index keeps no part of the session, so every symbol is printed while
   it is built. *)

(* What building an index reads and remembers. *)
type building = {
  session : Session.session;
  recorder : Resolutions.t;
  binder_sites : Navigation.site Resolutions.Ints.t;
  globals : Navigation.symbol Resolutions.Ints.t;
  local_types : (Resolutions.local * string option) list Resolutions.Ints.t;
      (* By the start of the binder's site: a few recent contexts. *)
  mutable remaining : int;  (** Bytes of text the index may still hold. *)
  mutable truncated : bool;
}

let text_limit = 4 * 1024 * 1024
let symbol_text_limit = 2048
let print_steps = 1_000_000

(* The text with at most [symbol_text_limit] bytes, or nothing once the index
   holds [text_limit]. *)
let bounded building text =
  let prefix = Utf8.prefix_length text ~limit:symbol_text_limit in
  let text =
    if prefix = String.length text then text else String.sub text 0 prefix ^ "…"
  in
  if String.length text > building.remaining then (
    building.truncated <- true;
    None)
  else (
    building.remaining <- building.remaining - String.length text;
    Some text)

(* A term that a stopped check left half built may not be readable. *)
let readable read =
  match read () with
  | value -> Some value
  | exception
      ( Term.Resource_exhausted _ | Term.Internal _ | Invalid_argument _
      | Not_found | Failure _ | Stack_overflow ) ->
      None

let print building names term =
  let { Session.core; meta_names; _ } = building.session in
  Option.bind
    (readable (fun () ->
         Print.print ~arguments:Print.Arguments.Visible
           ~meta_name:(Session.Ids.find_opt meta_names)
           core names term))
    (bounded building)

(* The value read back at [level], where solved metavariables show their
   solutions. *)
let read_back building level value =
  readable (fun () -> Eval.quote building.session.core level value)

(* {2 Names} *)

(* A source without a header or a file has no module name of its own: its
   names are shown unqualified. The prefix that such names have. *)
let anonymous_prefix building =
  match building.recorder.root with
  | Some (_, name, _) when String.length name > 0 && name.[0] = '<' ->
      Some (name ^ ".")
  | Some _ | None -> None

let shown building qualified =
  match anonymous_prefix building with
  | Some prefix when String.starts_with ~prefix qualified ->
      let dropped = String.length prefix in
      String.sub qualified dropped (String.length qualified - dropped)
  | Some prefix when String.equal prefix (qualified ^ ".") -> ""
  | Some _ | None -> qualified

(* No module at all where the name is that of an anonymous root. *)
let shown_module building name =
  match shown building name with
  | "" when Option.is_some (anonymous_prefix building) -> None
  | shown -> Some shown

let root_module building =
  Option.bind building.recorder.root (fun (_, name, _) ->
      shown_module building name)

let enclosing_module qualified =
  match String.rindex_opt qualified '.' with
  | Some dot when dot > 0 -> Some (String.sub qualified 0 dot)
  | _ -> None

(* The root's source text of a byte range. *)
let written building start length =
  Option.bind building.recorder.root (fun (tokens, _, _) ->
      Source.slice (Lex.source tokens) ~start ~length)
  |> Option.value ~default:""

(* {2 Symbols} *)

let named name kind =
  {
    Navigation.name;
    qualified = name;
    kind;
    type_ = None;
    module_name = None;
    builtins = [];
    relation = Navigation.Unrelated;
    site = None;
  }

(* The constructors or fields a hover lists beside a declaration, and the
   datatype or record of a constructor or field. *)
let relation building id (entry : Term.global) =
  let core = building.session.core in
  let short id = Term.short_name (Term.global core id).Term.name in
  let member id =
    let type_ = (Term.global core id).type_value in
    {
      Navigation.member_name = short id;
      member_type = Option.bind (read_back building 0 type_) (print building []);
    }
  in
  let members ids = List.map member (List.take 16 (Array.to_list ids)) in
  match entry.Term.definition with
  | Term.Datatype { Term.record = false; constructors; _ } ->
      Navigation.Constructors (members constructors)
  | Term.Datatype { Term.record = true; projections; _ } ->
      Navigation.Fields (members projections)
  | Term.Constructor { Term.datatype; _ } ->
      Navigation.Constructor_of (short datatype)
  | _ -> (
      match Session.Ids.find_opt building.session.fields id with
      | Some (record, _) -> Navigation.Field_of (short record)
      | None -> Navigation.Unrelated)

let global building id =
  match Resolutions.Ints.find_opt building.globals id with
  | Some symbol -> symbol
  | None ->
      let entry = Term.global building.session.core id in
      let site = Resolutions.Ints.find_opt building.recorder.sites id in
      let module_name =
        match site with
        | Some site -> Some site.Navigation.site_module
        | None -> enclosing_module entry.name
      in
      let builtins =
        Resolutions.Ints.find_opt building.recorder.builtins id
        |> Option.value ~default:[]
      in
      (* The text budget goes to what is printed first. *)
      let relation = relation building id entry in
      let type_ =
        read_back building 0 entry.type_value
        |> Option.value ~default:entry.type_
        |> print building []
      in
      let symbol =
        {
          Navigation.name = Term.short_name entry.Term.name;
          qualified = shown building entry.name;
          kind = global_kind building.session id;
          type_;
          module_name = Option.bind module_name (shown_module building);
          builtins;
          site;
          relation;
        }
      in
      Resolutions.Ints.replace building.globals id symbol;
      symbol

(* Uses of one binder in one context share the printed type. *)
let local_type building site (local : Resolutions.local) =
  let key =
    match site with Some site -> site.Navigation.site_start | None -> -1
  in
  let same_context ((other : Resolutions.local), _) =
    other.type_ == local.type_
    && other.binders == local.binders
    && other.level = local.level
  in
  let known =
    Option.value
      (Resolutions.Ints.find_opt building.local_types key)
      ~default:[]
  in
  match List.find_opt same_context known with
  | Some (_, text) -> text
  | None ->
      let names =
        List.map (fun (binder : Term.binder) -> binder.Term.name) local.binders
      in
      let text =
        Option.bind
          (read_back building local.level local.type_)
          (print building names)
      in
      (* Keep a few recent contexts per binder, so the search is short. *)
      Resolutions.Ints.replace building.local_types key
        ((local, text) :: List.take 7 known);
      text

(* A name that several constructors share. *)
let constructors building ids =
  let candidates = List.map (global building) ids in
  let qualified =
    List.map (fun (symbol : Navigation.symbol) -> symbol.qualified) candidates
  in
  {
    (List.hd candidates) with
    Navigation.type_ = None;
    qualified = String.concat " or " qualified;
  }

let local building start (local : Resolutions.local) =
  let site = Resolutions.Ints.find_opt building.binder_sites start in
  {
    (named local.name Navigation.Variable) with
    type_ = local_type building site local;
    module_name = root_module building;
    site;
  }

(* A generalizable variable has the type its declaration writes. *)
let generalizable building index =
  let variable = building.session.generalizables.(index) in
  let type_ =
    let tokens = variable.Session.variable_tokens in
    let first = Lex.token tokens variable.variable_type.first
    and last = Lex.token tokens variable.variable_type.last in
    Option.bind
      (Source.slice (Lex.source tokens) ~start:first.#start
         ~length:(last.#start + last.#length - first.#start))
      (bounded building)
  in
  let site =
    Resolutions.Ints.find_opt building.recorder.generalizable_sites index
  in
  {
    (named variable.variable Navigation.Generalizable) with
    type_;
    module_name = Option.map (fun site -> site.Navigation.site_module) site;
    site;
  }

let symbol building start length = function
  | Resolutions.Global id -> global building id
  | Resolutions.Constructors ids -> constructors building ids
  | Resolutions.Local variable -> local building start variable
  | Resolutions.Generalizable index -> generalizable building index
  | Resolutions.Module name ->
      {
        (named (Term.short_name name) Navigation.Module) with
        qualified = name;
        module_name = Some name;
        site = Hashtbl.find_opt building.recorder.module_sites name;
      }
  | Resolutions.Sort name ->
      {
        (named name Navigation.Sort) with
        qualified = "Agda.Primitive." ^ name;
        module_name = Some "Agda.Primitive";
      }
  | Resolutions.Literal (builtin, id) ->
      let type_symbol = global building id in
      {
        (named (written building start length) Navigation.Literal) with
        qualified = "";
        type_ = Some type_symbol.name;
        module_name = type_symbol.module_name;
        builtins = [ builtin ];
        site = type_symbol.site;
      }

(* {2 Building} *)

let binder_sites (recorder : Resolutions.t) =
  Resolutions.Ints.fold
    (fun start (_, target) uses ->
      match target with
      | Resolutions.Local local -> (start, local.name) :: uses
      | _ -> uses)
    recorder.uses []
  |> Resolutions.binder_sites recorder

(* Printing has its own step allowance, after which the checker's counters
   are restored, so building the index leaves the check's results as they
   were. *)
let with_print_steps (core : Term.t) build =
  let fuel = core.fuel and depth = core.depth in
  core.fuel <- print_steps;
  Fun.protect
    ~finally:(fun () ->
      core.fuel <- fuel;
      core.depth <- depth)
    build

(* What the root module's names resolved to. *)
let index (session : Session.session) (recorder : Resolutions.t) =
  let building =
    {
      session;
      recorder;
      binder_sites = binder_sites recorder;
      globals = Resolutions.Ints.create 64;
      local_types = Resolutions.Ints.create 64;
      remaining = text_limit;
      truncated = recorder.truncated;
    }
  in
  let occurrence start (length, target) occurrences =
    let symbol = symbol building start length target in
    { Navigation.start; length; symbol } :: occurrences
  in
  let occurrences =
    with_print_steps session.core (fun () ->
        Resolutions.Ints.fold occurrence recorder.uses [])
  in
  let source_length =
    match recorder.root with
    | Some (tokens, _, _) -> Source.length (Lex.source tokens)
    | None -> 0
  in
  Navigation.build ~source_length ~truncated:building.truncated occurrences
