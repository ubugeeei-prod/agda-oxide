(* The pinned development shell and the environment that a child receives.

   Entering the development shell evaluates the flake and runs its setup hooks
   for every task. That costs seconds in a worktree with uncommitted changes,
   where Nix cannot use its evaluation cache. Capture the shell's environment
   once for the current flake.nix and flake.lock, keep its store paths alive
   through a profile, and re-enter by executing this program with it. *)

(* The status of a [nix develop] that did not succeed. *)
exception Nix_failed of int

let split_assignment entry =
  match String.index_opt entry '=' with
  | Some index ->
      Some
        ( String.sub entry 0 index,
          String.sub entry (index + 1) (String.length entry - index - 1) )
  | None -> None

(* The current environment with each named variable replaced: [Some value]
   sets it and [None] removes it. Replacements come first. *)
let environment_with replacements =
  let retained =
    Unix.environment () |> Array.to_list
    |> List.filter (fun entry ->
           match split_assignment entry with
           | Some (name, _) -> not (List.mem_assoc name replacements)
           | None -> true)
  in
  let assignments =
    List.filter_map
      (fun (name, value) -> Option.map (fun value -> name ^ "=" ^ value) value)
      replacements
  in
  Array.of_list (assignments @ retained)

let on_path program =
  let directories =
    match Sys.getenv_opt "PATH" with
    | None -> []
    | Some paths -> String.split_on_char ':' paths
  in
  List.exists
    (fun directory ->
      let file =
        Filename.concat (if directory = "" then "." else directory) program
      in
      try
        Unix.access file [ Unix.X_OK ];
        not (Sys.is_directory file)
      with Unix.Unix_error _ | Sys_error _ -> false)
    directories

let directory = ".tools/nix"
let profile = Filename.concat directory "develop"

let cache_file () =
  let digest path = Digest.to_hex (Digest.file path) in
  Filename.concat directory
    (Printf.sprintf "develop_%s.env"
       (Digest.to_hex
          (Digest.string
             (String.concat "\000"
                [ "agx-develop-v1"; digest "flake.nix"; digest "flake.lock" ]))))

(* These describe one shell session or terminal rather than the toolchain.
   In particular, the shell's temporary directory is removed when it exits. *)
let session_variable name =
  List.mem name
    [
      "_";
      "OLDPWD";
      "PWD";
      "SHLVL";
      "SHELL";
      "TERM";
      "TMPDIR";
      "TMP";
      "TEMP";
      "TEMPDIR";
      "NIX_BUILD_TOP";
      "NIX_LOG_FD";
      "out";
    ]

(* Record each toolchain variable as a value to set, or as a prefix to the
   caller's value when the shell only prepended entries, as it does for PATH. *)
let record (name, value) =
  if session_variable name then None
  else
    match Sys.getenv_opt name with
    | Some outer when outer = value -> None
    | Some outer
      when outer <> "" && String.ends_with ~suffix:(":" ^ outer) value ->
        Some
          ( "prefix",
            name,
            String.sub value 0 (String.length value - String.length outer) )
    | _ -> Some ("set", name, value)

let capture ~ensure_directory cache =
  ensure_directory directory;
  let channel =
    Unix.open_process_args_in "nix"
      [| "nix"; "develop"; "--profile"; profile; "--command"; "env"; "-0" |]
  in
  let output = In_channel.input_all channel in
  (match Unix.close_process_in channel with
  | Unix.WEXITED 0 -> ()
  | Unix.WEXITED code -> raise (Nix_failed code)
  | Unix.WSIGNALED _ | Unix.WSTOPPED _ -> raise (Nix_failed 1));
  let records =
    String.split_on_char '\000' output
    |> List.filter_map split_assignment
    |> List.filter_map record
  in
  if not (List.exists (fun (_, name, _) -> name = "AGX_DEV_SHELL") records) then
    failwith "nix develop did not provide the development shell";
  let temporary = cache ^ ".tmp" in
  Out_channel.with_open_bin temporary (fun channel ->
      List.iter
        (fun (mode, name, value) ->
          List.iter
            (fun field ->
              output_string channel field;
              output_char channel '\000')
            [ mode; name; value ])
        records);
  Sys.rename temporary cache

let restore cache =
  let rec records = function
    | mode :: name :: value :: rest -> (mode, name, value) :: records rest
    | [ "" ] | [] -> []
    | _ -> failwith ("malformed development environment: " ^ cache)
  in
  (* A prefix applies to the caller's value, or stands alone without it. *)
  let resolve mode name recorded =
    match (mode, Sys.getenv_opt name) with
    | "set", _ -> recorded
    | "prefix", Some outer when outer <> "" -> recorded ^ outer
    | "prefix", _ ->
        let length = String.length recorded in
        if length > 0 && recorded.[length - 1] = ':' then
          String.sub recorded 0 (length - 1)
        else recorded
    | _ -> failwith ("malformed development environment: " ^ cache)
  in
  In_channel.with_open_bin cache In_channel.input_all
  |> String.split_on_char '\000'
  |> records
  |> List.map (fun (mode, name, recorded) ->
         (name, Some (resolve mode name recorded)))
  |> environment_with

(* The caller's environment with the development shell's variables, captured
   first when flake.nix or flake.lock changed. *)
let load ~ensure_directory =
  let cache = cache_file () in
  (* The profile is a garbage-collection root for the captured store paths;
     without it, capture the shell again. *)
  if not (Sys.file_exists cache && Sys.file_exists profile) then
    capture ~ensure_directory cache;
  restore cache
