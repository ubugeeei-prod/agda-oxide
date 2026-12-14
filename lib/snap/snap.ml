type proposal = { before : string option; after : string }

let max_bytes = 1024 * 1024
let max_path = 4096
let max_depth = 64
let max_entries = 16_384
let suffix = ".snap.new"
let fail path reason = failwith (Printf.sprintf "snapshot %s: %s" path reason)

let component name =
  let length = String.length name in
  length > 0 && length <= 240
  && name.[length - 1] <> '.'
  && name.[length - 1] <> ' '
  && String.for_all
       (fun byte ->
         byte >= ' ' && byte <> '\\' && byte <> ':' && byte <> '\127')
       name

let components path =
  if
    String.length path > max_path || not (String.ends_with ~suffix:".snap" path)
  then invalid_arg "Snap: expected a repository-relative .snap path";
  let parts = String.split_on_char '/' path in
  if List.length parts > max_depth || not (List.for_all component parts) then
    invalid_arg "Snap: expected a canonical repository-relative .snap path";
  parts

let lstat path =
  match Unix.lstat path with
  | stat -> Some stat
  | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None

let require_directory path =
  match lstat path with
  | Some { st_kind = Unix.S_DIR; _ } -> true
  | Some _ -> fail path "expected a real directory"
  | None -> false

let make_directory path =
  (try Unix.mkdir path 0o755 with Unix.Unix_error (Unix.EEXIST, _, _) -> ());
  if not (require_directory path) then fail path "directory disappeared"

let find_directory ~create path =
  if path = "" || String.length path > max_path then
    invalid_arg "Snap: invalid directory";
  let rec find depth path =
    if depth > max_depth then fail path "directory path is too deep";
    let parent = Filename.dirname path in
    if parent = path then Some path
    else
      match find (depth + 1) parent with
      | None -> None
      | Some parent ->
          let name = Filename.basename path in
          if name = "." then Some parent
          else if name = ".." then fail path "directory path contains .."
          else
            let path = Filename.concat parent name in
            if require_directory path then Some path
            else if create then (
              make_directory path;
              Some path)
            else None
  in
  find 0 path

let rec find_file ~create ~extension directory = function
  | [] -> assert false
  | [ name ] -> Some (Filename.concat directory (name ^ extension))
  | name :: parts ->
      let parent = Filename.concat directory name in
      if require_directory parent then find_file ~create ~extension parent parts
      else if create then (
        make_directory parent;
        find_file ~create ~extension parent parts)
      else None

let proposal_file ~create directory path =
  let parts = components path in
  match find_directory ~create directory with
  | None -> None
  | Some directory -> find_file ~create ~extension:".new" directory parts

let regular_file path =
  match lstat path with
  | None -> None
  | Some ({ st_kind = Unix.S_REG; _ } as stat) -> Some stat
  | Some _ -> fail path "expected a regular file"

let read_exact path descriptor length =
  let bytes = Bytes.create length in
  let rec fill offset =
    if offset < length then
      let count = Unix.read descriptor bytes offset (length - offset) in
      if count = 0 then fail path "file ended during read"
      else fill (offset + count)
  in
  fill 0;
  bytes

let read_file ~follow path read =
  let read descriptor =
    Fun.protect
      ~finally:(fun () -> Unix.close descriptor)
      (fun () ->
        let stat = Unix.fstat descriptor in
        if stat.st_kind <> Unix.S_REG then fail path "expected a regular file";
        (if not follow then
           match regular_file path with
           | Some current
             when current.st_ino = stat.st_ino && current.st_dev = stat.st_dev
             ->
               ()
           | _ -> fail path "file changed during open");
        let result = read descriptor stat.st_size in
        let extra = Bytes.create 1 in
        if Unix.read descriptor extra 0 1 <> 0 then
          fail path "file grew during read";
        result)
  in
  if (not follow) && Option.is_none (regular_file path) then None
  else
    match
      Unix.openfile path [ Unix.O_RDONLY; Unix.O_CLOEXEC; Unix.O_NONBLOCK ] 0
    with
    | descriptor -> Some (read descriptor)
    | exception Unix.Unix_error (Unix.ENOENT, _, _) -> None

let snapshot ~follow path =
  read_file ~follow path (fun descriptor length ->
      if length > max_bytes then fail path "snapshot exceeds 1 MiB";
      read_exact path descriptor length |> Bytes.unsafe_to_string)

let magic = "AGX-SNAP\001"
let header_bytes = String.length magic + 9

let write_proposal channel { before; after } =
  let header = Bytes.create header_bytes in
  let flag = String.length magic in
  Bytes.blit_string magic 0 header 0 flag;
  Bytes.set header flag (if Option.is_some before then '\001' else '\000');
  Bytes.set_int32_le header (flag + 1)
    (Int32.of_int (Option.fold ~none:0 ~some:String.length before));
  Bytes.set_int32_le header (flag + 5) (Int32.of_int (String.length after));
  output_bytes channel header;
  Option.iter (output_string channel) before;
  output_string channel after

let read_proposal path =
  read_file ~follow:false path (fun descriptor length ->
      let invalid () = fail path "invalid proposal record" in
      if length < header_bytes || length > header_bytes + (2 * max_bytes) then
        invalid ();
      let header = read_exact path descriptor header_bytes in
      let flag = String.length magic in
      if not (String.starts_with ~prefix:magic (Bytes.unsafe_to_string header))
      then invalid ();
      let present =
        match Bytes.get header flag with
        | '\000' -> false
        | '\001' -> true
        | _ -> invalid ()
      in
      let payload_size offset =
        let size = Bytes.get_int32_le header offset in
        if size < 0l || size > Int32.of_int max_bytes then invalid ();
        Int32.to_int size
      in
      let before_bytes = payload_size (flag + 1) in
      let after_bytes = payload_size (flag + 5) in
      if
        ((not present) && before_bytes <> 0)
        || length <> header_bytes + before_bytes + after_bytes
      then invalid ();
      let read length =
        read_exact path descriptor length |> Bytes.unsafe_to_string
      in
      let before = if present then Some (read before_bytes) else None in
      { before; after = read after_bytes })

let publish path ~perms ~write ~install =
  let temp, channel =
    Filename.open_temp_file ~temp_dir:(Filename.dirname path) ~perms
      ~mode:[ Open_binary ] ".agx-snap-" ".tmp"
  in
  Fun.protect
    ~finally:(fun () ->
      close_out_noerr channel;
      try Unix.unlink temp with Unix.Unix_error (Unix.ENOENT, _, _) -> ())
    (fun () ->
      write channel;
      close_out channel;
      install temp)

(* Replace any earlier proposal for [path] below [directory]. *)
let stage ~directory path proposal =
  let target ~create =
    match proposal_file ~create directory path with
    | Some target -> target
    | None -> fail path "proposal directory disappeared"
  in
  publish (target ~create:true) ~perms:0o600
    ~write:(fun channel -> write_proposal channel proposal)
    ~install:(fun temp ->
      let target = target ~create:false in
      ignore (regular_file target);
      Unix.rename temp target)

let check ~file ~path after =
  ignore (components path : string list);
  if String.length after > max_bytes then fail path "snapshot exceeds 1 MiB";
  let before = snapshot ~follow:true file in
  match before with
  | Some expected when String.equal expected after -> ()
  | _ -> (
      match Sys.getenv_opt "AGX_SNAP_DIR" with
      | None | Some "" -> fail path "mismatch, set AGX_SNAP_DIR to stage it"
      | Some directory ->
          stage ~directory path { before; after };
          fail path "proposal staged, review it before accepting")

let store ~root =
  match Sys.getenv_opt "AGX_SNAP_DIR" with
  | Some directory when directory <> "" ->
      if Filename.is_relative directory then Filename.concat root directory
      else directory
  | _ -> Filename.concat root ".tools/snap"

(* The snapshot path a proposal file below [prefix] stages, if its name is a
   valid [.snap.new] record. *)
let staged_path ~prefix name =
  if not (String.ends_with ~suffix name) then None
  else
    let name = String.sub name 0 (String.length name - String.length ".new") in
    if component name && String.length prefix + String.length name <= max_path
    then Some (prefix ^ name)
    else None

let pending ~directory =
  let remaining = ref max_entries in
  let rec walk depth prefix directory paths =
    let handle = Unix.opendir directory in
    Fun.protect
      ~finally:(fun () -> Unix.closedir handle)
      (fun () ->
        let rec entries paths =
          match Unix.readdir handle with
          | exception End_of_file -> paths
          | "." | ".." -> entries paths
          | name ->
              if !remaining = 0 then fail directory "too many proposal entries";
              decr remaining;
              entries (visit depth prefix directory name paths)
        in
        entries paths)
  (* Descend into a proposal subdirectory or collect a staged record. Other
     entries, including symbolic links, are skipped. *)
  and visit depth prefix directory name paths =
    let path = Filename.concat directory name in
    match lstat path with
    | Some { st_kind = Unix.S_DIR; _ } when component name ->
        if depth = max_depth then fail path "proposal directory is too deep";
        let prefix = prefix ^ name ^ "/" in
        if String.length prefix > max_path then
          fail path "proposal directory path is too long";
        walk (depth + 1) prefix path paths
    | Some { st_kind = Unix.S_REG; _ } -> (
        match staged_path ~prefix name with
        | Some path -> path :: paths
        | None -> paths)
    | _ -> paths
  in
  match find_directory ~create:false directory with
  | None -> []
  | Some directory -> walk 1 "" directory [] |> List.sort String.compare

let read ~directory ~path =
  Option.bind (proposal_file ~create:false directory path) read_proposal

let discard ~directory ~path =
  match proposal_file ~create:false directory path with
  | Some file when Option.is_some (regular_file file) -> (
      try Unix.unlink file with Unix.Unix_error (Unix.ENOENT, _, _) -> ())
  | _ -> ()

let accept ~directory ~root ~path =
  let parts = components path in
  let proposal =
    match read ~directory ~path with
    | Some proposal -> proposal
    | None -> fail path "no pending proposal"
  in
  let stale () = fail path "baseline changed, stage a new proposal" in
  let target ~create =
    match find_directory ~create:false root with
    | None -> fail root "snapshot root is missing"
    | Some root -> (
        match find_file ~create ~extension:"" root parts with
        | Some file -> file
        | None -> stale ())
  in
  let file = target ~create:(Option.is_none proposal.before) in
  publish file ~perms:0o644
    ~write:(fun channel -> output_string channel proposal.after)
    ~install:(fun temp ->
      let file = target ~create:false in
      if snapshot ~follow:false file <> proposal.before then stale ();
      match proposal.before with
      | Some _ -> Unix.rename temp file
      | None -> (
          try Unix.link temp file
          with Unix.Unix_error (Unix.EEXIST, _, _) -> stale ()));
  discard ~directory ~path
