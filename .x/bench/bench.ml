module JitTrial = Jit_trial

let agda_fixture, agda_workloads = Stages.(agda_fixture, agda_workloads)
let benchmark, profile = Measure.(benchmark, profile)

(* The production checking stages and the solver workloads. *)
let agda_suite () = agda_workloads () @ Solve.workloads ()

let usage =
  "Usage: performance <list|fixture|bench|bench-agda|profile> [WORKLOAD] \
   [OPTIONS]\n\
  \       performance jit-trial WORKLOAD ITERATIONS\n\
  \       performance dashboard VERIFICATION COMPATIBILITY SERIAL OUTPUT\n\
  \       performance bench-lsp AG2O [WORKLOAD] [OPTIONS]\n\
  \       performance bench-lsp-session AG2O FILE [OPTIONS]\n\
  \       performance corpus AG2O [OPTIONS]\n\
  \       performance corpus AG2O compare FIXTURE BEFORE AFTER"

let dashboard verification compatibility serial output =
  let read path = In_channel.with_open_bin path In_channel.input_all in
  let verification = Json.parse (read verification) in
  let hashes =
    match Json.member verification "source_hashes" with
    | Some (Json.String hashes) when hashes <> "" -> hashes
    | _ -> failwith "dashboard: missing verified source hashes; run ./x check"
  in
  (* BSD sha256sum, the one macOS ships, reads a check list from standard
     input only when it is named as "-"; GNU accepts that too. *)
  let checked =
    Exec.run ~input:hashes [ "sha256sum"; "--check"; "--status"; "-" ]
  in
  if checked.status <> Exec.Exited 0 then
    failwith "dashboard: source snapshot changed; run ./x check again";
  let svg =
    Dashboard.render ~verification
      ~compatibility:(Json.parse (read compatibility))
      ~serial:(read serial)
  in
  let temporary, channel =
    Filename.open_temp_file ~temp_dir:(Filename.dirname output) ".dashboard"
      ".svg"
  in
  Fun.protect
    ~finally:(fun () ->
      close_out_noerr channel;
      if Sys.file_exists temporary then Sys.remove temporary)
    (fun () ->
      output_string channel svg;
      close_out channel;
      Sys.rename temporary output);
  Printf.printf "dashboard: %s\n" output

let positive label value =
  if value <= 0 then raise (Arg.Bad (label ^ " must be positive"));
  value

type suite = Small | Agda
type mode = Benchmark of suite | Profile

let find_workload all name =
  match List.find_opt (fun workload -> workload.Workloads.name = name) all with
  | Some workload -> workload
  | None -> raise (Arg.Bad ("unknown workload: " ^ name))

(* Every workload of a suite, or the one named. *)
let run_benchmark suite ~iterations ~warmup ~runs name =
  let all, default =
    match suite with
    | Small -> (Workloads.workloads (), 20_000)
    | Agda -> (agda_suite (), 64)
  in
  let selected =
    match name with None -> all | Some name -> [ find_workload all name ]
  in
  let iterations = Option.value iterations ~default in
  benchmark ~report_work:(suite = Agda) ~iterations ~warmup ~runs selected

let run_profile ~iterations ~sampling_rate = function
  | None -> raise (Arg.Bad "profile requires a workload from performance list")
  | Some name ->
      let all, default =
        if String.starts_with ~prefix:"agda_" name then (agda_suite (), 64)
        else (Workloads.workloads (), 100_000)
      in
      let iterations = Option.value iterations ~default in
      profile ~iterations ~sampling_rate (find_workload all name)

let parse_and_run mode =
  let iterations = ref None in
  let warmup = ref 2 in
  let runs = ref 7 in
  let sampling_rate = ref 0.01 in
  let name = ref None in
  let select arg =
    if Option.is_some !name then raise (Arg.Bad "expected at most one workload");
    name := Some arg
  in
  let options =
    ( "--iterations",
      Arg.Int (fun value -> iterations := Some (positive "iterations" value)),
      " Operations per batch" )
    ::
    (match mode with
    | Benchmark _ ->
        [
          ( "--runs",
            Arg.Int (fun value -> runs := positive "runs" value),
            " Number of measured batches" );
          ( "--warmup",
            Arg.Int
              (fun value ->
                if value < 0 then raise (Arg.Bad "warmup must be nonnegative");
                warmup := value),
            " Warmup batches per workload" );
        ]
    | Profile ->
        [
          ( "--sampling-rate",
            Arg.Float
              (fun value ->
                if not (value > 0. && value <= 1.) then
                  raise (Arg.Bad "sampling rate must be in (0, 1]");
                sampling_rate := value),
            " Probability of sampling an allocated heap word" );
        ])
  in
  let argv = Array.sub Sys.argv 1 (Array.length Sys.argv - 1) in
  Arg.parse_argv ~current:(ref 0) argv options select usage;
  match mode with
  | Benchmark suite ->
      run_benchmark suite ~iterations:!iterations ~warmup:!warmup ~runs:!runs
        !name
  | Profile ->
      run_profile ~iterations:!iterations ~sampling_rate:!sampling_rate !name

let () =
  let module LspIo = Lsp_io in
  let module JsonRpc = Json_rpc in
  try
    match Array.to_list Sys.argv with
    | [ _; "--help" ] -> print_endline usage
    | [ _; "jit-trial"; workload; iterations ] ->
        JitTrial.run workload (positive "iterations" (int_of_string iterations))
    | [ _; "list" ] ->
        List.iter
          (fun workload -> print_endline workload.Workloads.name)
          (Workloads.workloads () @ agda_suite ())
    | [ _; "fixture" ] -> print_string (agda_fixture ~edited:false)
    | [ _; "fixture"; "edited" ] -> print_string (agda_fixture ~edited:true)
    | [ _; "dashboard"; verification; compatibility; serial; output ] ->
        dashboard verification compatibility serial output
    | _ :: "corpus" :: executable :: arguments ->
        Corpus.main executable arguments
    | _ :: "bench-lsp" :: executable :: arguments ->
        LspIo.main executable arguments
    | _ :: "bench-lsp-session" :: executable :: arguments ->
        Lsp_session.main executable arguments
    | _ :: "bench" :: _ -> parse_and_run (Benchmark Small)
    | _ :: "bench-agda" :: _ -> parse_and_run (Benchmark Agda)
    | _ :: "profile" :: _ -> parse_and_run Profile
    | _ -> raise (Arg.Bad usage)
  with
  | Arg.Help message -> print_string message
  | Arg.Bad message ->
      prerr_endline message;
      exit 2
  | Failure message
  | Sys_error message
  | Invalid_argument message
  | JsonRpc.Framing_error message ->
      prerr_endline ("performance: " ^ message);
      exit 1
  | Json.Error { offset; message } ->
      Printf.eprintf "performance: JSON byte %d: %s\n" offset message;
      exit 1
  | Json.Resource_exhausted | Json.Duplicate_member _ ->
      prerr_endline "performance: invalid or oversized JSON metadata";
      exit 1
  | Unix.Unix_error (error, operation, path) ->
      Printf.eprintf "performance: %s %s: %s\n" operation path
        (Unix.error_message error);
      exit 1
