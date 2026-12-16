(* Checkpoints of editor checks between a root's top-level declarations,
   kept for the next checks of the same file.

   A check of a file the store has seen resumes from the deepest checkpoint
   that the new text admits (see [Elab_checkpoints]) once every module the
   checkpoint's check loaded resolves to the same path, library, and bytes,
   as for the import prefixes of [Check_editor]. While it runs, the check
   takes new checkpoints: one before the first declaration that changed
   since the file's last check, where the next edits are likely to fall
   again, and checkpoints spaced by the root's steps before it, so that an
   edit anywhere earlier finds one nearby. The further checks of error
   recovery resume from checkpoints but take none: their texts are the
   file with failed declarations blanked out.

   Every check also tests [interrupt] at each boundary and stops with
   [Cancelled] when it holds. A checkpoint describes a complete check of
   the declarations before it, so a stopped check leaves only valid
   checkpoints behind.

   The store is bounded by a number of checkpoints and of kernel entries in
   all, evicting the least recently used. Per file it keeps at most two
   checkpoints at edited declarations and four spaced ones; spacing doubles
   when a fifth would be kept. *)

module Imports = Check_cache
module Request = Check_request

exception Cancelled

type stored = {
  checkpoint : Elab.checkpoint;
  inputs : Imports.import_input list;  (** Every module loaded before it. *)
  entries : int;
  focus : bool;  (** Taken before an edited declaration. *)
  mutable used : int;
}

type document = {
  path : string;
  mutable last : Source.t option;  (** The text of its last first check. *)
  mutable spacing : int;  (** Root steps between spaced checkpoints. *)
  mutable stored : stored list;
  mutable seen : int;
}

type statistics = { checkpoints : int; resumed : int; captured : int }

type t = {
  max_checkpoints : int;
  max_entries : int;
  max_inputs : int;
  max_bytes : int;
  mutable documents : document list;
  mutable clock : int;
  mutable resumed : int;
  mutable captured : int;
}

let max_documents = 16
let max_focus = 2
let max_spaced = 4
let first_spacing = 65_536
let min_spacing = 16_384

let create ~max_checkpoints ~max_entries ~max_inputs ~max_bytes =
  {
    max_checkpoints;
    max_entries;
    max_inputs;
    max_bytes;
    documents = [];
    clock = 0;
    resumed = 0;
    captured = 0;
  }

let all store =
  List.concat_map (fun document -> document.stored) store.documents

let statistics store =
  {
    checkpoints = List.length (all store);
    resumed = store.resumed;
    captured = store.captured;
  }

let tick store =
  store.clock <- store.clock + 1;
  store.clock

(* {1 One check} *)

(* The modules a check loaded so far, newest first, while within bounds. *)
type log = {
  mutable loaded : Imports.import_input list;
  mutable count : int;
  mutable bytes : int;
  mutable within : bool;
}

type check = {
  store : t;
  document : document option;  (** [None] when checkpoints are off. *)
  taking : bool;  (** Whether the check takes checkpoints. *)
  source : Source.t;
  syntax : Parse.t;
  first_token : int;  (** Checkpoints start after the leading imports. *)
  focus : int option;  (** The first byte of the first changed declaration. *)
  limit : int;  (** Spaced checkpoints stop at the first changed byte. *)
  mutable from : int;  (** The boundary the check resumed from, or -1. *)
  mutable last_steps : int;  (** The root's steps at the last checkpoint. *)
}

let source_of syntax = Lex.source (Parse.tokens syntax)

let starts syntax =
  let tokens = Parse.tokens syntax in
  List.map
    (fun (declaration : Parse.declaration) ->
      (Lex.token tokens declaration.token).#start)
    (Parse.declarations syntax)

let valid source (stored : stored) =
  let stop = Elab.Checkpoint.stop stored.checkpoint in
  let old = Elab.Checkpoint.source stored.checkpoint in
  Source.length source >= stop
  && Source.equal_slice old ~start:0 source ~other_start:0 ~length:stop

let document_for store path =
  match
    List.find_opt (fun document -> document.path = path) store.documents
  with
  | Some document -> document
  | None ->
      let document =
        { path; last = None; spacing = first_spacing; stored = []; seen = 0 }
      in
      let kept =
        List.filteri
          (fun index _ -> index < max_documents - 1)
          (List.sort
             (fun left right -> Int.compare right.seen left.seen)
             store.documents)
      in
      store.documents <- document :: kept;
      document

(* Start a check of [syntax] at [path]. A first check, unlike a further
   check of error recovery, drops the checkpoints its text no longer admits
   and decides where to take new ones: before the declaration holding the
   first byte that changed since the file's last check, and spaced up to
   that byte, or over the whole file when nothing changed. *)
let begin_check store ~enabled ~further ~path syntax =
  let source = source_of syntax in
  let check ?(taking = true) document ~focus ~limit =
    {
      store;
      document;
      taking;
      source;
      syntax;
      first_token = (Elab.import_prefix syntax).tokens;
      focus;
      limit;
      from = -1;
      last_steps = 0;
    }
  in
  if (not enabled) || store.max_checkpoints = 0 then
    check None ~focus:None ~limit:(-1)
  else
    let document = document_for store path in
    document.seen <- tick store;
    if further then check ~taking:false (Some document) ~focus:None ~limit:(-1)
    else (
      document.stored <- List.filter (valid source) document.stored;
      let changed =
        match document.last with
        | None -> None
        | Some last ->
            let length = min (Source.length last) (Source.length source) in
            let shared =
              Source.common_prefix last ~start:0 source ~other_start:0 ~length
            in
            if shared = length && Source.length last = Source.length source then
              None
            else Some shared
      in
      document.last <- Some source;
      match changed with
      | None -> check (Some document) ~focus:None ~limit:max_int
      | Some changed ->
          let focus =
            List.fold_left
              (fun found start ->
                if start <= changed then Some start else found)
              None (starts syntax)
          in
          check (Some document) ~focus ~limit:changed)

(* {1 Resuming} *)

(* The deepest checkpoint of the file that the text admits within the
   budget, with its plan. Checkpoints of every check of the file are
   candidates, those of a further check's own text included. *)
let resumption check ~document ?library ~navigating ~max_steps () =
  let candidates =
    List.sort
      (fun (left : stored) right ->
        Int.compare
          (Elab.Checkpoint.stop right.checkpoint)
          (Elab.Checkpoint.stop left.checkpoint))
      (List.filter (valid check.source) document.stored)
  in
  let rec first = function
    | [] -> None
    | (stored : stored) :: rest -> (
        if not (Elab.Checkpoint.fits stored.checkpoint ~max_steps) then
          first rest
        else
          match
            Elab.admits stored.checkpoint ?library ~path:document.path
              ~navigating check.syntax
          with
          | Some plan -> Some (stored, plan)
          | None -> first rest)
  in
  first candidates

(* Whether every module the checkpoint's check loaded still resolves to the
   same file. Each lookup is charged to [load] as a check would charge it. *)
let inputs_match (stored : stored) load =
  List.for_all
    (fun (input : Imports.import_input) ->
      match load input.name with
      | Request.Loaded (path, source, library) ->
          String.equal path input.path
          && library = input.library
          && String.equal (Source.bytes source) (Source.bytes input.source)
      | Request.Missing | Request.Conflicting_sources _ | Request.Refused _ ->
          false)
    stored.inputs

(* A module a checkpoint loaded changed: the file's other checkpoints
   loaded it too. *)
let forget check =
  Option.iter (fun document -> document.stored <- []) check.document

let resumed check (stored : stored) =
  stored.used <- tick check.store;
  check.store.resumed <- check.store.resumed + 1;
  check.from <- Elab.Checkpoint.stop stored.checkpoint;
  check.last_steps <- Elab.Checkpoint.steps stored.checkpoint

(* {1 Taking checkpoints} *)

let log store inputs =
  let log = { loaded = []; count = 0; bytes = 0; within = true } in
  let add (input : Imports.import_input) =
    log.count <- log.count + 1;
    log.bytes <- log.bytes + Source.length input.source;
    if log.count > store.max_inputs || log.bytes > store.max_bytes then (
      log.within <- false;
      log.loaded <- [])
    else if log.within then log.loaded <- input :: log.loaded
  in
  List.iter add inputs;
  (log, add)

(* The loader of a check that records what it loads. *)
let recording (log, add) load name =
  let reply = load name in
  (match reply with
  | Request.Loaded (path, source, library) when log.within ->
      add { Imports.name; path; source; library }
  | Request.Loaded _ | Request.Missing | Request.Conflicting_sources _
  | Request.Refused _ ->
      ());
  reply

(* Keep the newest of a kind, removing others first by least recent use. *)
let thin document =
  let focus, spaced =
    List.partition (fun (stored : stored) -> stored.focus) document.stored
  in
  let focus =
    List.filteri
      (fun index _ -> index < max_focus)
      (List.sort
         (fun (left : stored) right -> Int.compare right.used left.used)
         focus)
  in
  let spaced =
    if List.length spaced <= max_spaced then spaced
    else (
      document.spacing <- 2 * document.spacing;
      List.filteri
        (fun index _ -> index mod 2 = 1)
        (List.sort
           (fun (left : stored) right ->
             Int.compare
               (Elab.Checkpoint.stop left.checkpoint)
               (Elab.Checkpoint.stop right.checkpoint))
           spaced))
  in
  document.stored <- focus @ spaced

(* Evict the least recently used checkpoints of any file until the store
   is within its bounds. *)
let rec bound store =
  let every = all store in
  let entries =
    List.fold_left
      (fun total (stored : stored) -> total + stored.entries)
      0 every
  in
  if List.length every > store.max_checkpoints || entries > store.max_entries
  then
    match
      List.fold_left
        (fun oldest (stored : stored) ->
          match oldest with
          | Some (found : stored) when found.used <= stored.used -> oldest
          | _ -> Some stored)
        None every
    with
    | None -> ()
    | Some oldest ->
        List.iter
          (fun document ->
            document.stored <-
              List.filter (fun other -> other != oldest) document.stored)
          store.documents;
        bound store

let keep check document checkpoint ~focus (log, _) =
  let entries = Elab.Checkpoint.entries checkpoint in
  if entries <= check.store.max_entries then (
    let stored =
      {
        checkpoint;
        inputs = List.rev log.loaded;
        entries;
        focus;
        used = tick check.store;
      }
    in
    document.stored <- stored :: document.stored;
    check.store.captured <- check.store.captured + 1;
    thin document;
    bound check.store)

(* The boundary handler of a check: it stops the check when [interrupt]
   holds, and takes the checkpoints [begin_check] decided on. *)
let boundary check ?interrupt recorded =
  let tokens = Parse.tokens check.syntax in
  {
    Elab.reach =
      (fun ~remaining ~steps ~capture ->
        (match interrupt with
        | Some interrupted when interrupted () -> raise Cancelled
        | Some _ | None -> ());
        match (check.document, remaining) with
        | Some document, (next : Parse.declaration) :: _
          when check.taking && (fst recorded).within
               && next.token >= check.first_token ->
            let start = (Lex.token tokens next.token).#start in
            let at_focus = check.focus = Some start in
            let spaced =
              start <= check.limit
              && steps - check.last_steps >= max min_spacing document.spacing
            in
            let known =
              start = check.from
              || List.exists
                   (fun (stored : stored) ->
                     Elab.Checkpoint.stop stored.checkpoint = start)
                   document.stored
            in
            if (at_focus || spaced) && not known then (
              check.last_steps <- steps;
              Option.iter
                (fun checkpoint ->
                  keep check document checkpoint ~focus:at_focus recorded)
                (capture ()))
        | _ -> ());
  }
