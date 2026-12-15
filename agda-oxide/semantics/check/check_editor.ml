module Imports = Check_cache
module Request = Check_request

(* Checked import prefixes kept across editor rechecks. An entry is the
   structural checkpoint after a root's leading imports, found by the
   root's library and its significant tokens up to its last leading import,
   and valid while every recorded input resolves to the same path, library,
   and bytes. *)
type editor_entry = {
  key : string;
  inputs : Imports.import_input list;
  checkpoint : Elab.Import_snapshot.serial;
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
}

let default_editor_limits =
  {
    max_prefixes = 8;
    max_steps = 16_000_000;
    max_entries = 1_048_576;
    max_bytes = 32 * 1024 * 1024;
    max_inputs = 4096;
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
}

type editor_imports = {
  eval_mode : Core.eval_mode;
  safe : bool;
  rewriting : bool;
  limits : editor_limits;
  mutable prefixes : editor_entry list;
  mutable clock : int;
  mutable statistics : editor_statistics;
}

let editor_imports ?(eval_mode = Core.Reference) ?(safe = false)
    ?(rewriting = false) ?(limits = default_editor_limits) () =
  if
    limits.max_prefixes < 0 || limits.max_steps < 0 || limits.max_entries < 0
    || limits.max_bytes < 0 || limits.max_inputs < 0
  then invalid_arg "Check.editor_imports: negative limit";
  {
    eval_mode;
    safe;
    rewriting;
    limits;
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
      };
  }

let editor_statistics cache =
  let sum field = List.fold_left (fun total entry -> total + field entry) 0 in
  {
    cache.statistics with
    prefixes = List.length cache.prefixes;
    retained_steps = sum (fun entry -> entry.entry_steps) cache.prefixes;
    retained_entries = sum (fun entry -> entry.entry_entries) cache.prefixes;
    retained_bytes = sum (fun entry -> entry.entry_bytes) cache.prefixes;
  }

let tally cache update = cache.statistics <- update cache.statistics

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
  if not alone then
    tally cache (fun total -> { total with refusals = total.refusals + 1 })
  else
    let rec evict () =
      if not (fits (editor_statistics cache)) then (
        let oldest =
          List.fold_left
            (fun oldest entry ->
              match oldest with
              | Some found when found.used <= entry.used -> oldest
              | _ -> Some entry)
            None cache.prefixes
        in
        Option.iter
          (fun oldest ->
            cache.prefixes <-
              List.filter (fun entry -> entry != oldest) cache.prefixes;
            tally cache (fun total ->
                { total with evictions = total.evictions + 1 }))
          oldest;
        evict ())
    in
    evict ();
    cache.prefixes <- entry :: cache.prefixes;
    tally cache (fun total -> { total with captures = total.captures + 1 })

let touch cache entry =
  cache.clock <- cache.clock + 1;
  entry.used <- cache.clock

(* Check the root and keep the checkpoint after its last leading import,
   when every import of the prefix completed and was observed in order. *)
let record_prefix ?library cache ~session ~max_steps ?navigate ~path ~load ~key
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
          tally cache (fun total ->
              { total with refusals = total.refusals + 1 }))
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
          (match Elab.Import_snapshot.capture_forked checked ~max_steps with
          | Some checkpoint ->
              let entry =
                {
                  key;
                  inputs = List.rev !inputs;
                  checkpoint;
                  sites = Resolutions.imported recorder;
                  entry_steps = Elab.Import_snapshot.serial_steps checkpoint;
                  entry_entries = Elab.Import_snapshot.serial_entries checkpoint;
                  entry_bytes = !bytes;
                  used = 0;
                }
              in
              touch cache entry;
              admit cache entry
          | None ->
              tally cache (fun total ->
                  { total with refusals = total.refusals + 1 }));
          stop ()
      | next :: rest, _ when String.equal observed next -> expected := rest
      | _ -> stop ()
  in
  let navigate = Option.value navigate ~default:ignore in
  Request.check_syntax ?library ~session ~load ~observe ~navigate
    ~recorder:record ~path syntax

let from_syntax_editor ?library cache ~max_steps ?navigate ~path ~load
    ~speculate syntax =
  Request.guard (fun () ->
      let session () =
        Elab.session ~eval_mode:cache.eval_mode ~max_steps ~safe:cache.safe
          ~rewriting:cache.rewriting ()
      in
      let fresh load =
        Request.check_syntax ?library ~session
          ~load:(Request.with_embedded load)
          ?navigate ~path syntax
      in
      let prefix = Elab.import_prefix syntax in
      match prefix.imports with
      | [] -> fresh load
      | names -> (
          let key = editor_key ?library syntax prefix in
          let record load =
            record_prefix ?library cache ~session ~max_steps ?navigate ~path
              ~load:(Request.with_embedded load)
              ~key names syntax
          in
          match List.find_opt (fun entry -> entry.key = key) cache.prefixes with
          | None -> record load
          | Some entry -> (
              let root = Elab.root_name ~path syntax in
              if
                entry.entry_steps > max_steps
                || List.exists
                     (fun (input : Imports.import_input) -> input.name = root)
                     entry.inputs
              then fresh load
              else
                let probe, rewind = speculate () in
                let probe = Request.with_embedded probe in
                let matches (input : Imports.import_input) =
                  match probe input.name with
                  | Request.Loaded (path, source, library) ->
                      String.equal path input.path
                      && library = input.library
                      && String.equal (Source.bytes source)
                           (Source.bytes input.source)
                  | Request.Missing | Request.Conflicting_sources _
                  | Request.Refused _ ->
                      false
                in
                if not (List.for_all matches entry.inputs) then (
                  cache.prefixes <-
                    List.filter (fun other -> other != entry) cache.prefixes;
                  tally cache (fun total ->
                      { total with invalidations = total.invalidations + 1 });
                  record (rewind ()))
                else
                  match
                    Elab.Import_snapshot.restore_serial entry.checkpoint
                      ~max_steps
                  with
                  | None -> fresh (rewind ())
                  | Some restored -> (
                      touch cache entry;
                      tally cache (fun total ->
                          { total with hits = total.hits + 1 });
                      (* The recorded steps include the root's own work up
                         to its last import, which the restored check does
                         again. Its fuel there becomes the recorded
                         remainder, as in a check of every import. *)
                      let core = Elab.core restored in
                      core.fuel <- max_steps;
                      let expected = ref names in
                      let observe observed _ =
                        match !expected with
                        | [ last ] when String.equal observed last ->
                            expected := [];
                            core.fuel <- max_steps - entry.entry_steps
                        | next :: rest when String.equal observed next ->
                            expected := rest
                        | _ -> expected := []
                      in
                      match
                        Request.check_syntax ?library
                          ~session:(fun () -> restored)
                          ~load:probe ~observe ?navigate
                          ~recorder:(fun () -> Resolutions.restore entry.sites)
                          ~path syntax
                      with
                      | Error { kind = Resource; _ }
                        when cache.eval_mode <> Core.Reference ->
                          (* An evaluation cache starts empty in a restored
                             session, so its step count can differ. *)
                          fresh (rewind ())
                      | result -> result))))
