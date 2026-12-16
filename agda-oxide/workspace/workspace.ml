type resource =
  | Source_bytes
  | Total_bytes
  | Documents
  | Uri_identities
  | Uri_bytes

exception Resource_exhausted of resource
exception Already_open
exception Closed_document
exception Stale_version

type document = {
  owner : unit ref;
  engine : Incremental.engine;
  uri : string;
  identity : int;
  mutable version : int;
  mutable open_ : bool;
  mutable bytes : int;
  input : Source.t Incremental.input;
  tokens : (Lex.t, Check.diagnostic) result Incremental.query;
  syntax : (Parse.t, Check.diagnostic) result Incremental.query;
  checked : Recovery.outcome Incremental.query;
  formatted : (Fmt.edit list, Check.diagnostic) result Incremental.query;
  linted : (Lint.report, Check.diagnostic) result Incremental.query;
  proved : (Prove.t, Check.diagnostic) result Incremental.query;
  positions : Index.t Incremental.query;
}

type t = {
  owner : unit ref;
  engine : Incremental.engine;
  uris : Intern.t;
  documents : document option array;
  max_documents : int;
  max_source_bytes : int;
  max_total_bytes : int;
  max_steps : int;
  imports : Check.editor_imports;
  mutable open_count : int;
  mutable bytes : int;
}

let default_max_steps = 1_000_000

let create ?(max_documents = 128) ?(max_uris = 4096)
    ?(max_source_bytes = 16 * 1024 * 1024) ?(max_total_bytes = 64 * 1024 * 1024)
    ?(max_steps = default_max_steps) ?(hash_seed = 0)
    ?(import_limits = Check.default_editor_limits) () =
  if
    max_documents < 0 || max_uris < 0 || max_source_bytes < 0
    || max_total_bytes < 0 || max_steps < 0
  then invalid_arg "Workspace.create: negative limit";
  {
    owner = ref ();
    engine = Incremental.create ();
    uris =
      Intern.create_with_limits ~seed:hash_seed ~capacity:max_uris
        ~max_bytes:(2 * 1024 * 1024)
        ~max_length:8192 ~max_bucket_length:64;
    documents = Array.make max_uris None;
    max_documents;
    max_source_bytes;
    max_total_bytes;
    max_steps;
    imports = Check.editor_imports ~limits:import_limits ();
    open_count = 0;
    bytes = 0;
  }

let max_steps workspace = workspace.max_steps
let imports workspace = workspace.imports

(* A document checked without a file reader sees only the embedded library,
   whose checked imports the workspace's cache keeps between edits. Error
   recovery's further checks give their remaining budget. *)
let embedded_only _ = Check.Missing

let check_embedded workspace ?max_steps ~navigate syntax =
  Check.from_syntax_editor workspace.imports ~further:(Option.is_some max_steps)
    ~max_steps:(Option.value max_steps ~default:workspace.max_steps)
    ~navigate ~path:"<source>" ~load:embedded_only
    ~speculate:(fun () -> (embedded_only, fun () -> embedded_only))
    syntax

let uri_source uri =
  if String.length uri > 8192 then raise (Resource_exhausted Uri_bytes);
  if uri = "" || not (Utf8.valid uri) then invalid_arg "Workspace: invalid URI";
  Source.of_string uri

let find workspace ~uri =
  let source = uri_source uri in
  match
    Intern.lookup workspace.uris source ~start:0 ~length:(String.length uri)
  with
  | None -> None
  | Some symbol -> workspace.documents.(Intern.index workspace.uris symbol)

let check_size workspace ~replacing source =
  let bytes = Source.length source in
  if bytes > workspace.max_source_bytes then
    raise (Resource_exhausted Source_bytes);
  if bytes > workspace.max_total_bytes - (workspace.bytes - replacing) then
    raise (Resource_exhausted Total_bytes)

let tooling_limit () =
  Error (Check.resource_diagnostic "tooling resource budget exhausted")

let with_tokens tokens action =
  Result.bind tokens (fun tokens ->
      match Check.lexical_diagnostic tokens with
      | Some diagnostic -> Error diagnostic
      | None -> (
          try Ok (action tokens)
          with Fmt.Resource_exhausted -> tooling_limit ()))

(* A fresh query graph over one document's source: tokens, syntax, checking,
   formatting, linting, proof search, and positions. *)
let create_document workspace symbol ~version source =
  let engine = workspace.engine in
  let uri = Intern.spelling workspace.uris symbol in
  let max_bytes = workspace.max_source_bytes in
  let max_steps = workspace.max_steps in
  let input =
    Incremental.input engine
      ~equal:(fun left right -> Source.bytes left = Source.bytes right)
      source
  in
  let derive compute = Incremental.derive engine ~equal:( == ) compute in
  let tokens =
    derive (fun reader ->
        Check.scan ~path:uri ~max_bytes
          (Incremental.read reader (Incremental.source input)))
  in
  let syntax =
    derive (fun reader ->
        Result.bind (Incremental.read reader tokens) Check.parse)
  in
  let checked =
    derive (fun reader ->
        match Incremental.read reader syntax with
        | Error error as failure ->
            {
              Recovery.result = failure;
              errors = [ error ];
              navigation = Check.no_navigation ();
            }
        | Ok syntax ->
            (* An editor check continues past errors for the editor's
               diagnostics and names; its result is the first check's. *)
            Recovery.check ~max_steps ~path:"<source>"
              ~run:(check_embedded workspace) syntax)
  in
  let proved =
    derive (fun reader ->
        Result.bind
          (Incremental.read reader syntax)
          (Prove.from_syntax ~max_steps))
  in
  let formatted =
    derive (fun reader -> with_tokens (Incremental.read reader tokens) Fmt.plan)
  in
  let linted =
    derive (fun reader ->
        with_tokens (Incremental.read reader tokens) Lint.inspect)
  in
  let positions =
    derive (fun reader ->
        Index.create ~max_bytes
          (Incremental.read reader (Incremental.source input)))
  in
  {
    owner = workspace.owner;
    engine;
    uri;
    identity = Intern.index workspace.uris symbol;
    version;
    open_ = true;
    bytes = Source.length source;
    input;
    tokens;
    syntax;
    checked;
    formatted;
    linted;
    proved;
    positions;
  }

let open_document workspace ~uri ~version source =
  let spelling = uri_source uri in
  if Option.is_some (find workspace ~uri) then raise Already_open;
  if workspace.open_count = workspace.max_documents then
    raise (Resource_exhausted Documents);
  check_size workspace ~replacing:0 source;
  let symbol =
    try
      Intern.intern workspace.uris spelling ~start:0 ~length:(String.length uri)
    with
    | Intern.Capacity_exhausted -> raise (Resource_exhausted Uri_identities)
    | Intern.Resource_exhausted _ -> raise (Resource_exhausted Uri_bytes)
  in
  let document = create_document workspace symbol ~version source in
  workspace.documents.(document.identity) <- Some document;
  workspace.open_count <- workspace.open_count + 1;
  workspace.bytes <- workspace.bytes + document.bytes;
  document

let ensure_open document = if not document.open_ then raise Closed_document

let ensure_owner workspace (document : document) =
  if workspace.owner != document.owner then
    invalid_arg "Workspace: foreign document";
  ensure_open document

let source_byte_limit workspace document =
  ensure_owner workspace document;
  min workspace.max_source_bytes
    (workspace.max_total_bytes - (workspace.bytes - document.bytes))

let change workspace document ~version source =
  ensure_owner workspace document;
  if version <= document.version then raise Stale_version;
  check_size workspace ~replacing:document.bytes source;
  Incremental.set workspace.engine document.input source;
  workspace.bytes <- workspace.bytes - document.bytes + Source.length source;
  document.bytes <- Source.length source;
  document.version <- version

let close workspace document =
  ensure_owner workspace document;
  workspace.documents.(document.identity) <- None;
  workspace.open_count <- workspace.open_count - 1;
  workspace.bytes <- workspace.bytes - document.bytes;
  document.open_ <- false

let uri (document : document) = document.uri

let version document =
  ensure_open document;
  document.version

let read document query =
  ensure_open document;
  Incremental.get document.engine query

let source document = read document (Incremental.source document.input)
let tokens document = read document document.tokens
let syntax document = read document document.syntax
let check document = (read document document.checked).Recovery.result
let errors document = (read document document.checked).Recovery.errors
let resolutions document = (read document document.checked).Recovery.navigation
let navigation document = Check.navigation_index (resolutions document)
let fmt document = read document document.formatted
let lint document = read document document.linted
let prove document = read document document.proved
let positions document = read document document.positions

type statistics = { scans : int; parses : int; checks : int; proofs : int }

let statistics document =
  ensure_open document;
  {
    scans = Incremental.executions document.tokens;
    parses = Incremental.executions document.syntax;
    checks = Incremental.executions document.checked;
    proofs = Incremental.executions document.proved;
  }
