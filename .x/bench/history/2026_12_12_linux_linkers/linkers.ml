(* Run in a fresh checkout. Use distinct build directories and retain the
   cargo target directory between rounds. Only the final native linker
   search path changes. *)
let target = "agda-oxide/bin/agx.exe"
let output = ".tools/linker_results"
let variants = [| "default"; "mold"; "wild" |]
let directory name = ".tools/link_" ^ name

let run program args =
  let pid =
    Unix.create_process program
      (Array.of_list (program :: args))
      Unix.stdin Unix.stdout Unix.stderr
  in
  if snd (Unix.waitpid [] pid) <> Unix.WEXITED 0 then failwith program

let capture program args =
  let ic =
    Unix.open_process_args_in program (Array.of_list (program :: args))
  in
  let result = In_channel.input_all ic in
  if Unix.close_process_in ic <> Unix.WEXITED 0 then failwith program;
  result

let reference = ref None

let check name exe =
  let comment = capture "readelf" [ "-p"; ".comment"; exe ] in
  let signature word =
    String.split_on_char '\n' (String.lowercase_ascii comment)
    |> List.exists (fun line -> String.split_on_char ' ' line |> List.mem word)
  in
  print_endline comment;
  let selected =
    if signature "mold" then "mold"
    else if signature "wild" then "wild"
    else "default"
  in
  if selected <> name then failwith ("unexpected linker for " ^ name);
  let result =
    capture exe
      [
        "check";
        "--jobs";
        "1";
        ".x/fixtures/owned/identity.agda";
        ".x/fixtures/owned/nat.agda";
      ]
  in
  match !reference with
  | None when result <> "" ->
      reference := Some result;
      print_string result
  | Some expected when result = expected -> ()
  | _ -> failwith "checker output changed"

let measure csv kind round name =
  let dir = directory name in
  let build =
    Printf.sprintf "_link_%s_%d" name (if kind = "clean" then round + 1 else 0)
  in
  let exe = build ^ "/default/" ^ target in
  if kind = "relink" then Unix.unlink exe;
  let params =
    if name = "default" then "_"
    else "_,ccopt=-B" ^ Filename.concat (Sys.getcwd ()) dir ^ "/"
  in
  Printf.printf "%s %d %s\n%!" kind round name;
  let start = Unix.gettimeofday () in
  run "env"
    [
      "OCAMLPARAM=" ^ params;
      "dune";
      "build";
      "--cache=disabled";
      "-j";
      "16";
      "--build-dir";
      build;
      target;
    ];
  let elapsed = Unix.gettimeofday () -. start in
  check name exe;
  Printf.fprintf csv "%s,%d,%s,%.6f,%d\n%!" kind round name elapsed
    (Unix.stat exe).st_size

let () =
  Unix.mkdir output 0o755;
  Array.iter
    (fun name ->
      let dir = directory name in
      Unix.mkdir dir 0o755;
      if name <> "default" then (
        let executable = if name = "mold" then "ld.mold" else "ld.wild" in
        let path =
          Filename.concat (Sys.getcwd ())
            (".tools/" ^ name ^ "/bin/" ^ executable)
        in
        run path [ "--version" ];
        Unix.symlink path (dir ^ "/ld")))
    variants;
  Out_channel.with_open_text (output ^ "/times.csv") (fun csv ->
      output_string csv "workload,round,linker,wall_s,bytes\n";
      let rounds kind count =
        for round = 0 to count - 1 do
          for i = 0 to 2 do
            measure csv kind round variants.((round + i) mod 3)
          done
        done
      in
      rounds "warmup" 1;
      rounds "relink" 12;
      rounds "clean" 3)
