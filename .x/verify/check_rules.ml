(* The Dune rules that check-rules generates for the [@@self] and [@lint]
   aliases, as text. *)

let rule buffer ?(extra = []) ?(siblings = false) ~alias ~action sources =
  Printf.bprintf buffer "(rule (alias %s)\n" alias;
  Buffer.add_string buffer " (deps (sandbox always) (:sources\n";
  let file path = Printf.bprintf buffer "  %S\n" ("../" ^ path) in
  (* Dune tracks new siblings through the glob. Keep each matched proof
     as a separate required dependency so that removing it still fails. *)
  let proof path = siblings && Filename.check_suffix path ".agda" in
  let seen = Hashtbl.create 16 in
  List.iter
    (fun path ->
      if proof path then (
        let directory = Filename.dirname path in
        if not (Hashtbl.mem seen directory) then (
          Hashtbl.add seen directory ();
          Printf.bprintf buffer "  (glob_files %S)\n"
            ("../" ^ directory ^ "/*.agda")))
      else file path)
    sources;
  Buffer.add_string buffer " )\n";
  List.iter (fun path -> if proof path then file path) sources;
  List.iter file extra;
  Buffer.add_string buffer " )\n";
  Printf.bprintf buffer " (action (chdir %%{workspace_root}\n  %s)))\n" action

let modes = [ "reference"; "cached"; "native"; "projection" ]

(* Each checker already parallelizes across sources. Run the modes in
   sequence so that they do not compete for the same domains. *)
let ag2o_checks ?(safe = true) includes =
  let checks =
    modes
    |> List.map (fun mode ->
           Printf.sprintf
             "(run %%{exe:../agda-oxide/bin/ag2o.exe} check %s%s--eval-mode %s \
              %%{sources})"
             (if safe then "--safe " else "")
             includes mode)
    |> String.concat "\n   "
  in
  "(ignore-stdout (progn\n   " ^ checks ^ "))"

let self ~prelude specifications =
  let includes =
    match prelude with
    | Some directory -> "--include " ^ directory ^ " "
    | None -> ""
  in
  let buffer = Buffer.create 16384 in
  rule buffer ~siblings:true ~alias:"self" ~action:(ag2o_checks includes)
    specifications;
  Buffer.contents buffer

let libraries ~modules resolved =
  let buffer = Buffer.create 4096 in
  List.iter
    (fun ((library : Agda_library.t), dependencies) ->
      match modules library with
      | [] -> ()
      | library_modules ->
          let includes =
            dependencies
            |> List.map (fun (dependency : Agda_library.t) ->
                   "--include " ^ dependency.directory ^ " ")
            |> String.concat ""
          in
          rule buffer ~alias:"self"
            ~action:(ag2o_checks ~safe:(not library.foreign) includes)
            ~extra:
              (library.file
              :: List.concat_map
                   (fun (dependency : Agda_library.t) ->
                     dependency.file :: modules dependency)
                   dependencies)
            library_modules)
    resolved;
  Buffer.contents buffer

let lint ~action sources =
  let module Directories = Map.Make (String) in
  let groups =
    List.fold_right
      (fun path groups ->
        Directories.update (Filename.dirname path)
          (fun group -> Some (path :: Option.value ~default:[] group))
          groups)
      sources Directories.empty
  in
  let buffer = Buffer.create 65536 in
  Directories.iter
    (fun _ paths -> rule buffer ~siblings:true ~alias:"lint" ~action paths)
    groups;
  Buffer.contents buffer
