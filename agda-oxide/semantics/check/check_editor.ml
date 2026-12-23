module Imports = Check_cache
module Request = Check_request
module ImportSnapshot = Elab.Import_snapshot
module Checkpoints = Check_checkpoints

(* Checked import prefixes kept across editor rechecks. An entry is the
   structural checkpoint after a root's leading imports, found by the
   root's library and its significant tokens up to its last leading import,
   and valid while every recorded input resolves to the same path, library,
   and bytes. *)
type editor_entry = {
  key : string;
  inputs : Imports.import_input list;
  checkpoint : ImportSnapshot.serial;
  sites : Resolutions.imported;
  entry_steps : int;
  entry_entries : int;
  entry_bytes : int;
  mutable used : int;
}

type editor_limits = {
  max_prefixes : int;
  max_steps : int;
  max_entries : int;
  max_bytes : int;
  max_inputs : int;
  max_checkpoints : int;
  max_checkpoint_entries : int;
}

let default_editor_limits =
  {
    max_prefixes = 8;
    max_steps = 16_000_000;
    max_entries = 1_048_576;
    max_bytes = 32 * 1024 * 1024;
    max_inputs = 4096;
    max_checkpoints = 8;
    max_checkpoint_entries = 1_048_576;
  }

type editor_statistics = {
  prefixes : int;
  retained_steps : int;
  retained_entries : int;
  retained_bytes : int;
  hits : int;
  captures : int;
  invalidations : int;
  evictions : int;
  refusals : int;
  checkpoints : int;
  resumed : int;
  checkpoints_taken : int;
}

type editor_imports = {
  eval_mode : Term.eval_mode;
  safe : bool;
  rewriting : bool;
  limits : editor_limits;
  checkpoints : Checkpoints.t;
  mutable prefixes : editor_entry list;
  mutable clock : int;
  mutable statistics : editor_statistics;
}

let editor_imports ?(eval_mode = Term.Reference) ?(safe = false)
    ?(rewriting = false) ?(limits = default_editor_limits) () =
  if
    limits.max_prefixes < 0 || limits.max_steps < 0 || limits.max_entries < 0
    || limits.max_bytes < 0 || limits.max_inputs < 0
    || limits.max_checkpoints < 0
    || limits.max_checkpoint_entries < 0
  then invalid_arg "Check.editor_imports: negative limit";
  {
    eval_mode;
    safe;
    rewriting;
    limits;
    checkpoints =
      Checkpoints.create ~max_checkpoints:limits.max_checkpoints
        ~max_entries:limits.max_checkpoint_entries ~max_inputs:limits.max_inputs
        ~max_bytes:limits.max_bytes;
    prefixes = [];
    clock = 0;
    statistics =
      {
        prefixes = 0;
        retained_steps = 0;
        retained_entries = 0;
        retained_bytes = 0;
        hits = 0;
        captures = 0;
        invalidations = 0;
        evictions = 0;
        refusals = 0;
        checkpoints = 0;
        resumed = 0;
        checkpoints_taken = 0;
      };
  }

let editor_statistics cache =
  let sum field = List.fold_left (fun total entry -> total + field entry) 0 in
  let checkpoints = Checkpoints.statistics cache.checkpoints in
  {
    cache.statistics with
    checkpoints = checkpoints.checkpoints;
    resumed = checkpoints.resumed;
    checkpoints_taken = checkpoints.captured;
    prefixes = List.length cache.prefixes;
    retained_steps = sum (fun entry -> entry.entry_steps) cache.prefixes;
    retained_entries = sum (fun entry -> entry.entry_entries) cache.prefixes;
    retained_bytes = sum (fun entry -> entry.entry_bytes) cache.prefixes;
  }

let tally cache update = cache.statistics <- update cache.statistics

let count_refusal cache =
  tally cache (fun total -> { total with refusals = total.refusals + 1 })

let remove cache entry =
  cache.prefixes <- List.filter (fun other -> other != entry) cache.prefixes

let least_recently_used cache =
  List.fold_left
    (fun oldest entry ->
      match oldest with
      | Some found when found.used <= entry.used -> oldest
      | _ -> Some entry)
    None cache.prefixes

(* What the root contributes to its import prefix: its library flags, the
   names it imports, and the spelling of its significant tokens up to its
   last leading import, each preceded by its length. Comments and layout
   before the imports do not select another prefix. *)
let editor_key ?(library = Request.No_library) syntax
    (prefix : Elab.import_prefix) =
  let key = Buffer.create 1024 in
  let add text =
    Buffer.add_string key (string_of_int (String.length text));
    Buffer.add_char key ':';
    Buffer.add_string key text
  in
  (match library with
  | Request.No_library -> add "none"
  | Library { file; flags } ->
      add "library";
      add file;
      List.iter add flags
  | Library_error message ->
      add "error";
      add message);
  add "imports";
  List.iter add prefix.imports;
  add "tokens";
  let tokens = Parse.tokens syntax in
  for token = 0 to prefix.tokens - 1 do
    if not (Lex.is_trivia (Lex.kind tokens token)) then
      add (Lex.text tokens token)
  done;
  Buffer.contents key

(* Remove the least recently used prefixes until the cache admits one more
   of the given size, or refuse a prefix larger than the whole cache. *)
let admit cache entry =
  let limits = cache.limits in
  let fits (total : editor_statistics) =
    total.prefixes < limits.max_prefixes
    && total.retained_steps + entry.entry_steps <= limits.max_steps
    && total.retained_entries + entry.entry_entries <= limits.max_entries
    && total.retained_bytes + entry.entry_bytes <= limits.max_bytes
  in
  let alone =
    1 <= limits.max_prefixes
    && entry.entry_steps <= limits.max_steps
    && entry.entry_entries <= limits.max_entries
    && entry.entry_bytes <= limits.max_bytes
  in
  let rec evict () =
    if not (fits (editor_statistics cache)) then (
      Option.iter
        (fun oldest ->
          remove cache oldest;
          tally cache (fun total ->
              { total with evictions = total.evictions + 1 }))
        (least_recently_used cache);
      evict ())
  in
  if not alone then count_refusal cache
  else (
    evict ();
    cache.prefixes <- entry :: cache.prefixes;
    tally cache (fun total -> { total with captures = total.captures + 1 }))

let touch cache entry =
  cache.clock <- cache.clock + 1;
  entry.used <- cache.clock

(* Check the root and keep the checkpoint after its last leading import,
   when every import of the prefix completed and was observed in order. *)
let record_prefix ?library ?boundary cache ~session ?navigate ~path ~load ~key
    names syntax =
  let limits = cache.limits in
  let inputs = ref [] and loads = ref 0 and bytes = ref 0 in
  let recording = ref true in
  let stop () =
    recording := false;
    inputs := []
  in
  let load name =
    let reply = load name in
    (match reply with
    | Request.Loaded (path, source, library) when !recording ->
        incr loads;
        bytes := !bytes + Source.length source;
        if !loads > limits.max_inputs || !bytes > limits.max_bytes then (
          stop ();
          count_refusal cache)
        else inputs := { Imports.name; path; source; library } :: !inputs
    | Request.Loaded _ | Request.Missing | Request.Conflicting_sources _
    | Request.Refused _ ->
        ());
    reply
  in
  (* Declaration sites are recorded even when the caller does not navigate,
     so that a later check restoring the prefix can. *)
  let recorder = ref None in
  let record () =
    let created = Resolutions.create () in
    recorder := Some created;
    created
  in
  let expected = ref names in
  let observe observed checked =
    if !recording then
      match (!expected, !recorder) with
      | [ last ], Some recorder when String.equal observed last ->
          (match ImportSnapshot.capture_forked checked with
          | Some checkpoint ->
              let entry =
                {
                  key;
                  inputs = List.rev !inputs;
                  checkpoint;
                  sites = Resolutions.imported recorder;
                  entry_steps = ImportSnapshot.serial_steps checkpoint;
                  entry_entries = ImportSnapshot.serial_entries checkpoint;
                  entry_bytes = !bytes;
                  used = 0;
                }
              in
              touch cache entry;
              admit cache entry
          | None -> count_refusal cache);
          stop ()
      | next :: rest, _ when String.equal observed next -> expected := rest
      | _ -> stop ()
  in
  let navigate = Option.value navigate ~default:ignore in
  Request.check_syntax ?library ?boundary ~session ~load ~observe ~navigate
    ~recorder:record ~path syntax

(* One editor check of a document. *)
type editor_check = {
  cache : editor_imports;
  tracking : Checkpoints.check;
  library : Request.library option;
  interrupt : (unit -> bool) option;
  navigate : (Request.navigation -> unit) option;
  max_steps : int;
  path : string;
  speculate : unit -> Request.loader * (unit -> Request.loader);
      (** A loader that probes imports, and the loader that replays them. *)
  syntax : Parse.t;
}

let new_session { cache; max_steps; _ } () =
  Elab.session ~eval_mode:cache.eval_mode ~max_steps ~safe:cache.safe
    ~rewriting:cache.rewriting ()

(* The recording loader and the boundary handler of a check that starts with
   [inputs] already loaded. *)
let started request inputs =
  let recorded = Checkpoints.log request.cache.checkpoints inputs in
  ( Checkpoints.recording recorded,
    Checkpoints.boundary request.tracking ?interrupt:request.interrupt recorded
  )

let check_fresh ({ library; navigate; path; syntax; _ } as request) load =
  let recording, boundary = started request [] in
  Request.check_syntax ?library ~boundary ~session:(new_session request)
    ~load:(recording (Request.with_embedded load))
    ?navigate ~path syntax

let check_recorded ({ library; navigate; path; syntax; _ } as request) ~key
    names load =
  let recording, boundary = started request [] in
  record_prefix ?library ~boundary request.cache ~session:(new_session request)
    ?navigate ~path
    ~load:(recording (Request.with_embedded load))
    ~key names syntax

(* Whether a prefix fits the step budget and does not load the root itself. *)
let applies { max_steps; path; syntax; _ } entry =
  let root = Elab.root_name ~path syntax in
  ImportSnapshot.serial_fits entry.checkpoint ~max_steps
  && not
       (List.exists
          (fun (input : Imports.import_input) -> input.name = root)
          entry.inputs)

(* Check the root from the session restored after a prefix's imports. *)
let check_restored ({ cache; library; navigate; path; syntax; _ } as request)
    entry restored ~probe ~rewind =
  touch cache entry;
  tally cache (fun total -> { total with hits = total.hits + 1 });
  let recording, boundary = started request entry.inputs in
  match
    Request.check_syntax ?library ~boundary
      ~session:(fun () -> restored)
      ~load:(recording probe) ?navigate
      ~recorder:(fun () -> Resolutions.restore entry.sites)
      ~path syntax
  with
  | Error { kind = Resource; _ } when cache.eval_mode <> Term.Reference ->
      (* An evaluation cache starts empty in a restored session, so its step
         count can differ. *)
      check_fresh request (rewind ())
  | result -> result

let check_from_prefix ({ cache; max_steps; _ } as request) entry ~key names =
  let probe, rewind = request.speculate () in
  let probe = Request.with_embedded probe in
  if not (List.for_all (Imports.unchanged probe) entry.inputs) then (
    remove cache entry;
    tally cache (fun total ->
        { total with invalidations = total.invalidations + 1 });
    check_recorded request ~key names (rewind ()))
  else
    match ImportSnapshot.restore_serial entry.checkpoint ~max_steps with
    | None -> check_fresh request (rewind ())
    | Some restored -> check_restored request entry restored ~probe ~rewind

(* Check from the root's leading imports, reusing or recording their
   prefix. *)
let check_from_imports ({ cache; library; syntax; _ } as request) load =
  let prefix = Elab.import_prefix syntax in
  match prefix.imports with
  | [] -> check_fresh request load
  | names -> (
      let key = editor_key ?library syntax prefix in
      match List.find_opt (fun entry -> entry.key = key) cache.prefixes with
      | None -> check_recorded request ~key names load
      | Some entry when applies request entry ->
          check_from_prefix request entry ~key names
      | Some _ -> check_fresh request load)

(* Check from a checkpoint inside the root, when every module its check loaded
   is unchanged. *)
let check_resumed ({ tracking; library; path; max_steps; _ } as request)
    (stored : Checkpoints.stored) plan =
  let probe, rewind = request.speculate () in
  let probe = Request.with_embedded probe in
  if not (Checkpoints.inputs_match stored probe) then (
    Checkpoints.forget tracking;
    check_from_imports request (rewind ()))
  else
    let recording, boundary = started request stored.inputs in
    match
      Elab.resume ~boundary plan ~max_steps ~load:(recording probe) ?library
        ~path ()
    with
    | None -> check_from_imports request (rewind ())
    | Some resumed ->
        Checkpoints.resumed tracking stored;
        Request.elaborate ?navigate:request.navigate ~path request.syntax
          (fun () -> resumed)

let from_syntax_editor ?library ?(further = false) ?interrupt cache ~max_steps
    ?navigate ~path ~load ~speculate syntax =
  Request.guard (fun () ->
      (* Checkpoints need the reference evaluator, whose steps do not depend
         on a cache that a copy starts without. *)
      let tracking =
        Checkpoints.begin_check cache.checkpoints
          ~enabled:(cache.eval_mode = Term.Reference)
          ~further ~path syntax
      in
      let request =
        {
          cache;
          tracking;
          library;
          interrupt;
          navigate;
          max_steps;
          path;
          speculate;
          syntax;
        }
      in
      (* The deepest checkpoint the text admits. *)
      let resumption =
        Option.bind tracking.document (fun document ->
            Checkpoints.resumption tracking ~document ?library
              ~navigating:(Option.is_some navigate) ~max_steps ())
      in
      match resumption with
      | None -> check_from_imports request load
      | Some (stored, plan) -> check_resumed request stored plan)
