module Request = Check_request

type import_input = {
  name : string;
  path : string;
  source : Source.t;
  library : Request.library;
}

type 'snapshot import_prefix = {
  inputs : import_input list;
  snapshot : 'snapshot;
}

type 'snapshot publication =
  | Pending
  | Unrequested
  | Finished of 'snapshot import_prefix option

type flight = {
  demand : bool Atomic.t;
  publication : Elab.Import_snapshot.t publication Atomic.t;
  ready : Semaphore.Counting.t;
}

type import_cache = {
  eval_mode : Core.eval_mode;
  safe : bool;
  rewriting : bool;
  flights : (string * flight) list Atomic.t;
}

type claim = Produce of flight | Follow of flight | Bypass

let import_cache ?(eval_mode = Core.Reference) ?(safe = false)
    ?(rewriting = false) () =
  { eval_mode; safe; rewriting; flights = Atomic.make [] }

let new_flight demand =
  {
    demand = Atomic.make demand;
    publication = Atomic.make Pending;
    ready = Semaphore.Counting.make 0;
  }

(* The registry has at most eight entries, newest first. At capacity, a new
   name replaces the oldest one whose only check finished without a second
   demand. Pending and published entries stay. *)
let rec retire_unrequested = function
  | [] -> Null
  | ((_, flight) as entry) :: rest -> (
      match (retire_unrequested rest, Atomic.get flight.publication) with
      | This kept, _ -> This (entry :: kept)
      | Null, Unrequested -> This rest
      | Null, (Pending | Finished _) -> Null)

let rec claim cache name =
  let entries = Atomic.get cache in
  match List.assoc_opt name entries with
  | Some flight -> (
      let publication = Atomic.get flight.publication in
      (match publication with
      | Pending -> Atomic.set flight.demand true
      | _ -> ());
      match publication with
      | Unrequested ->
          let flight = new_flight true in
          let entries' = (name, flight) :: List.remove_assoc name entries in
          if Atomic.compare_and_set cache entries entries' then Produce flight
          else claim cache name
      | Pending | Finished _ -> Follow flight)
  | None -> (
      let entries' =
        if List.length entries < 8 then This entries
        else retire_unrequested entries
      in
      match entries' with
      | Null -> Bypass
      | This entries' ->
          let flight = new_flight false in
          if Atomic.compare_and_set cache entries ((name, flight) :: entries')
          then Produce flight
          else claim cache name)

let publish flight result =
  Atomic.set flight.publication result;
  Semaphore.Counting.release flight.ready

let abandon flight =
  match Atomic.get flight.publication with
  | Pending -> publish flight (Finished None)
  | Unrequested | Finished _ -> ()

let await flight =
  match Atomic.get flight.publication with
  | Pending ->
      Semaphore.Counting.acquire flight.ready;
      Semaphore.Counting.release flight.ready;
      Atomic.get flight.publication
  | result -> result

let reuse_import ?library ~session ~max_steps ~path ~load ~speculate ~fits
    ~restore syntax { inputs; snapshot } =
  let root = Elab.root_name ~path syntax in
  if
    (not (fits snapshot ~max_steps))
    || List.exists (fun (input : import_input) -> input.name = root) inputs
  then Request.check_syntax ?library ~session ~load ~path syntax
  else
    let probe, rewind = speculate () in
    let load = Request.with_embedded probe in
    let matches (input : import_input) =
      match load input.name with
      | Request.Loaded (path, source, library) ->
          String.equal path input.path
          && String.equal (Source.bytes source) (Source.bytes input.source)
          && library = input.library
      | Request.Missing | Request.Conflicting_sources _ | Request.Refused _ ->
          false
    in
    let retry () =
      Request.check_syntax ?library ~session
        ~load:(Request.with_embedded (rewind ()))
        ~path syntax
    in
    let restored =
      if List.for_all matches inputs then restore snapshot ~max_steps else None
    in
    match restored with
    | Some session -> (
        match
          Request.check_syntax ?library
            ~session:(fun () -> session)
            ~load ~path syntax
        with
        | Ok _ as result -> result
        | Error _ -> retry ())
    | None -> retry ()

let record_import ?library ~session ~max_steps ~path ~load ~name ~demand
    ~capture ~publish syntax =
  let inputs = ref [] and count = ref 0 and bytes = ref 0 in
  let recording = ref true in
  let load name =
    let reply = load name in
    (match reply with
    | Request.Loaded (path, source, library) when !recording ->
        incr count;
        bytes := !bytes + Source.length source;
        if !count > 256 || !bytes > 1024 * 1024 then (
          recording := false;
          inputs := [];
          publish (Finished None))
        else inputs := { name; path; source; library } :: !inputs
    | Request.Loaded _ | Request.Missing | Request.Conflicting_sources _
    | Request.Refused _ ->
        ());
    reply
  in
  let observe observed checked =
    if !recording then (
      recording := false;
      let result =
        if String.equal observed name && demand () then
          Finished
            (Option.map
               (fun snapshot -> { inputs = List.rev !inputs; snapshot })
               (capture checked ~max_steps))
        else Unrequested
      in
      inputs := [];
      (* Save the completed import before checking any declarations in its root. *)
      publish result)
  in
  Request.check_syntax ?library ~session ~load ~observe ~path syntax

let check_cached ?library cache ~max_steps ~path ~load ~speculate syntax =
  let load = Request.with_embedded load in
  let session () =
    Elab.session ~eval_mode:cache.eval_mode ~max_steps ~safe:cache.safe
      ~rewriting:cache.rewriting ()
  in
  let fresh () = Request.check_syntax ?library ~session ~load ~path syntax in
  match Elab.leading_import syntax with
  | None -> fresh ()
  | Some name ->
      let rec run () =
        match claim cache.flights name with
        | Bypass -> fresh ()
        | Produce flight ->
            Fun.protect
              ~finally:(fun () -> abandon flight)
              (fun () ->
                record_import ?library ~session ~max_steps ~path ~load ~name
                  ~demand:(fun () -> Atomic.get flight.demand)
                  ~capture:Elab.Import_snapshot.capture
                  ~publish:(publish flight) syntax)
        | Follow flight -> (
            match await flight with
            | Unrequested -> run ()
            | Finished (Some prefix) ->
                reuse_import ?library ~session ~max_steps ~path ~load ~speculate
                  ~fits:Elab.Import_snapshot.fits
                  ~restore:Elab.Import_snapshot.restore syntax prefix
            | Finished None | Pending -> fresh ())
      in
      run ()

let from_syntax_cached ?library cache ~max_steps ~path ~load ~speculate syntax =
  Request.guard (fun () ->
      check_cached ?library cache ~max_steps ~path ~load ~speculate syntax)

type serial_entry =
  | Seen
  | Saved of Elab.Import_snapshot.serial import_prefix option

type serial_import_cache = {
  eval_mode : Core.eval_mode;
  safe : bool;
  rewriting : bool;
  mutable entries : (string * serial_entry) list;
  mutable has_large : bool;
}

let serial_import_cache ?(eval_mode = Core.Reference) ?(safe = false)
    ?(rewriting = false) () =
  { eval_mode; safe; rewriting; entries = []; has_large = false }

(* The list has at most eight entries, newest first. Keep finalized
   decisions and remove the oldest observation of a single demand. *)
let rec retire_oldest_seen = function
  | [] -> Null
  | ((_, state) as entry) :: rest -> (
      match (retire_oldest_seen rest, state) with
      | This kept, _ -> This (entry :: kept)
      | Null, Seen -> This rest
      | Null, Saved _ -> Null)

let from_syntax_serial ?library cache ~max_steps ~path ~load ~speculate syntax =
  Request.guard (fun () ->
      let load = Request.with_embedded load in
      let session () =
        Elab.session ~eval_mode:cache.eval_mode ~max_steps ~safe:cache.safe
          ~rewriting:cache.rewriting ()
      in
      let fresh () =
        Request.check_syntax ?library ~session ~load ~path syntax
      in
      match Elab.leading_import syntax with
      | None -> fresh ()
      | Some name -> (
          match List.assoc_opt name cache.entries with
          | Some (Saved (Some prefix)) ->
              reuse_import ?library ~session ~max_steps ~path ~load ~speculate
                ~fits:Elab.Import_snapshot.serial_fits
                ~restore:Elab.Import_snapshot.restore_serial syntax prefix
          | Some Seen ->
              let publish = function
                | Finished prefix ->
                    Option.iter
                      (fun saved ->
                        if Elab.Import_snapshot.is_large saved.snapshot then
                          cache.has_large <- true)
                      prefix;
                    cache.entries <-
                      (name, Saved prefix)
                      :: List.remove_assoc name cache.entries
                | Pending | Unrequested -> ()
              in
              record_import ?library ~session ~max_steps ~path ~load ~name
                ~demand:(fun () -> true)
                ~capture:
                  (Elab.Import_snapshot.capture_serial
                     ~allow_large:(not cache.has_large))
                ~publish syntax
          | None ->
              let entries =
                if List.length cache.entries < 8 then This cache.entries
                else retire_oldest_seen cache.entries
              in
              (match entries with
              | Null -> ()
              | This entries -> cache.entries <- (name, Seen) :: entries);
              fresh ()
          | Some (Saved None) -> fresh ()))
