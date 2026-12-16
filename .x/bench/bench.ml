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

(* The compared runs share source, encoded outputs and step budgets. Each
   trial below prepares its program once and returns the operation measured
   for one iteration. *)

let trial_header =
  "module trial where\n\
   open import Agda.Builtin.Bool\n\
   open import Agda.Builtin.Nat\n"

(* A Boolean-indexed type family and the main that computes in it. *)
let trial_family =
  "F : Bool → Set\n\
   F false = Nat\n\
   F true = Bool\n\
   main : (b : Bool) → F b\n\
   main false = 42\n\
   main true = false\n"

(* 512 definitions whose types reduce through [F]. *)
let trial_uses () =
  String.concat ""
    (List.init 512 (fun i ->
         Printf.sprintf "v%d : F %s\nv%d = %s\n" i
           (if i mod 2 = 0 then "false" else "true")
           i
           (if i mod 2 = 0 then "42" else "true")))

let trial_source body = Source.of_string (trial_header ^ body)

let trial_check mode source =
  match Check.run ~path:"trial.agda" ~eval_mode:mode source with
  | Ok c -> c
  | Error d -> failwith d.message

let trial_entry checked = Check.Hir.global_count checked - 1

module RuntimeJit = Runtime_jit

let family_result = function
  | true -> RuntimeJit.Bool false
  | false -> RuntimeJit.Nat 42

(* [multiply], [selector], [chain]: run a closed main. *)
let closed_trial workload =
  let body, expected =
    match workload with
    | "multiply" -> ("main : Nat\nmain = 6 * 7\n", RuntimeJit.Nat 42)
    | "selector" ->
        ( "f : Bool → Bool → Bool\n\
           f false x = x\n\
           f true x = false\n\
           main : Bool\n\
           main = f false true\n",
          RuntimeJit.Bool true )
    | _ ->
        ( "a0 : Nat\na0 = 1\n"
          ^ String.concat ""
              (List.init 254 (fun i ->
                   Printf.sprintf "a%d : Nat\na%d = a%d\n" (i + 1) (i + 1) i))
          ^ "main : Nat\nmain = a254\n",
          RuntimeJit.Nat 1 )
  in
  let checked = trial_check Term.Reference (trial_source body) in
  let entry = trial_entry checked in
  fun _ ->
    if RuntimeJit.run (Sys.opaque_identity checked) ~entry <> Ok expected then
      failwith "closed result"

(* [prepare], [reuse], [interpret], [lookup], [known]: call the indexed main
   through prepared, cached, residual, or specialized code. *)
let indexed_trial workload =
  let checked = trial_check Term.Reference (trial_source trial_family) in
  let entry = trial_entry checked in
  let prepare session = Result.get_ok (RuntimeJit.prepare session ~entry) in
  let session = RuntimeJit.session checked in
  let code = prepare session in
  let residual =
    Result.get_ok (RuntimeJit.specialize checked ~entry ~argument:None)
  in
  let run =
    match workload with
    | "prepare" ->
        fun b -> RuntimeJit.call (prepare (RuntimeJit.session checked)) b
    | "lookup" -> fun b -> RuntimeJit.call (prepare session) b
    | "known" ->
        fun b ->
          RuntimeJit.interpret
            (Result.get_ok
               (RuntimeJit.specialize checked ~entry ~argument:(Some b)))
            b
    | "interpret" -> RuntimeJit.interpret residual
    | _ -> RuntimeJit.call code
  in
  fun i ->
    let b = i land 1 = 1 in
    if run b <> family_result b then failwith "indexed result"

(* [nat-*]: specialize a Boolean-indexed natural main to a known constant. *)
let known_natural_trial workload =
  let no, yes, equations =
    match workload with
    | "nat-offsets" -> (43, 84, "main false = a95 + 1\nmain true = 2 * a95\n")
    | "nat-frame" | "nat-frame-source" ->
        ( 921654,
          1843254,
          "main false = frame + 54\nmain true = 54 + 2 * frame\n" )
    | "nat-distinct" -> (43, 84, "main false = a95 + 1\nmain true = 2 * a94\n")
    | "nat-branches" -> (42, 7, "main false = 42\nmain true = 7\n")
    | "nat-split" -> (42, 7, "main false = a95\nmain true = 7\n")
    | "nat-literal" -> (42, 42, "main _ = 42\n")
    | _ -> (42, 42, "main _ = a95\n")
  in
  let definitions =
    match workload with
    | "nat-literal" | "nat-branches" -> ""
    | "nat-frame" | "nat-frame-source" ->
        "width : Nat\n\
         width = 640\n\
         height : Nat\n\
         height = 480\n\
         row : Nat\n\
         row = width * 3\n\
         frame : Nat\n\
         frame = row * height\n"
    | _ ->
        "a0 : Nat\na0 = 42\n"
        ^ String.concat ""
            (List.init 95 (fun i ->
                 Printf.sprintf "a%d : Nat\na%d = a%d\n" (i + 1) (i + 1) i))
  in
  let input = trial_source (definitions ^ "main : Bool → Nat\n" ^ equations) in
  let checked = trial_check Term.Reference input in
  let fresh = workload = "nat-frame-source" in
  fun i ->
    let checked = if fresh then trial_check Term.Reference input else checked in
    let b = i land 1 = 1 in
    let expected = if b then yes else no in
    if
      RuntimeJit.specialize checked ~entry:(trial_entry checked)
        ~argument:(Some b)
      <> Ok (RuntimeJit.Constant (Nat expected))
    then failwith "known natural result"

(* [scalar-source] checks and prepares per call; [scalar-batch] prepares once
   per 64 calls. *)
let scalar_trial workload =
  let input = trial_source trial_family in
  let check_source () = trial_check Term.Reference input in
  let checked = check_source () in
  let calls = if workload = "scalar-batch" then 64 else 1 in
  fun i ->
    let checked = if calls = 1 then check_source () else checked in
    let code =
      Result.get_ok
        (RuntimeJit.prepare
           (RuntimeJit.session checked)
           ~entry:(trial_entry checked))
    in
    for j = 0 to calls - 1 do
      let b = (i + j) land 1 = 1 in
      if RuntimeJit.call code b <> family_result b then
        failwith "indexed result"
    done

(* [vector-*]: project the head of a nonempty vector argument. *)
let vector_trial workload =
  let body =
    {|data Vec (A : Set) : Nat → Set where
  nil : Vec A zero
  cons : {n : Nat} → A → Vec A n → Vec A (suc n)
main : {n : Nat} → Bool → Vec Nat (suc n) → Nat
main false _ = zero
main true (cons x _) = x
|}
  in
  let source = trial_source body in
  let checked = trial_check Term.Reference source in
  let entry = trial_entry checked in
  let vector = Option.get (RuntimeJit.nonempty_vector [: 7 :]) in
  let other = Option.get (RuntimeJit.nonempty_vector [: 42; 9 :]) in
  let long =
    Option.get (RuntimeJit.nonempty_vector (Iarray.init 4096 (fun _ -> 7)))
  in
  let session = RuntimeJit.session checked in
  let prepare session vector =
    Result.get_ok (RuntimeJit.prepare ~vector session ~entry)
  in
  let code = prepare session vector in
  let raw = Iarray.init 1024 (fun _ -> 7) in
  fun i ->
    let b = i land 1 = 1 in
    let changed_head = workload = "vector-head" && i land 2 <> 0 in
    let program =
      match workload with
      | "vector-source" ->
          let checked = trial_check Term.Reference source in
          let xs = Option.get (RuntimeJit.nonempty_vector raw) in
          Result.get_ok
            (RuntimeJit.prepare ~vector:xs (RuntimeJit.session checked) ~entry)
      | "vector-head" ->
          prepare session (if changed_head then other else vector)
      | "vector-prepare" -> prepare (RuntimeJit.session checked) vector
      | "vector-tail" -> prepare session (if b then long else vector)
      | _ -> code
    in
    let expected = if not b then 0 else if changed_head then 42 else 7 in
    if RuntimeJit.call program b <> RuntimeJit.Nat expected then
      failwith "vector projection"

(* [head-*] evaluate a type head and [field-*] a projected field with the
   core evaluator. A field trial publishes its core so that the caller can
   count projection hits. *)
let evaluation_trial ~projections workload =
  let mode =
    match workload with
    | "head-native" -> Term.Native
    | "head-cached" -> Term.Cached
    | "field-projection" -> Term.Projection
    | _ -> Term.Reference
  in
  let session = Elab.session ~eval_mode:mode () in
  let core = session.core in
  let fields = String.starts_with ~prefix:"field-" workload in
  let definitions =
    if fields then
      {|data Choice : Set where
  left right : Nat → Nat → Choice
pick : Choice → Nat
pick (left x _) = x
pick (right _ y) = y
|}
    else trial_family
  in
  let syntax =
    Result.get_ok
      (Result.bind (Check.scan (trial_source definitions)) Check.parse)
  in
  let load name =
    match Library.find name with
    | None -> Elab.Missing
    | Some bytes ->
        Elab.Loaded
          ("<builtin>/" ^ name, Source.of_string bytes, Elab.No_library)
  in
  ignore (Elab.check session ~path:"trial.agda" ~load syntax);
  let global name =
    let rec find i =
      if i < 0 then failwith name
      else if core.globals.(i).name = name then i
      else find (i - 1)
    in
    find (core.global_count - 1)
  in
  if fields then (
    let fn = Term.Def (global "trial.pick") in
    let call name =
      Term.App
        ( fn,
          Term.App
            ( Term.App (Term.Con (global name), Term.Lit (Term.Nat 17)),
              Term.Lit (Term.Nat 42) ) )
    in
    let left = call "trial.left" and right = call "trial.right" in
    projections := Some core;
    fun i ->
      let term, expected = if i land 1 = 0 then (left, 17) else (right, 42) in
      match Eval.eval core [] term with
      | Term.VLit (Term.Nat n) when n = expected -> ()
      | _ -> failwith "projected field")
  else
    let fn = Term.Def (global "trial.F") in
    let no = Term.App (fn, Term.Con core.bool_false)
    and yes = Term.App (fn, Term.Con core.bool_true) in
    let nat = global "Agda.Builtin.Nat.Nat"
    and bool = global "Agda.Builtin.Bool.Bool" in
    fun i ->
      let term, expected = if i land 1 = 0 then (no, nat) else (yes, bool) in
      match Eval.eval core [] term with
      | Term.VDef (id, []) when id = expected -> ()
      | _ -> failwith "type head"

(* [reference], [cached], [native]: check the family's uses, alternating with
   an edited copy, in one evaluator mode. The latest result and its evaluator
   hits are kept for the report. *)
let checking_trial ~latest ~measured_hits workload =
  let mode =
    match workload with
    | "native" -> Term.Native
    | "cached" -> Term.Cached
    | _ -> Term.Reference
  in
  let uses = trial_uses () in
  let original = trial_source (trial_family ^ uses) in
  let edited =
    trial_source (trial_family ^ uses ^ "edit : F true\nedit = false\n")
  in
  let expected s =
    let c = trial_check Term.Reference s in
    (Check.declarations c, Check.remaining_steps c)
  in
  let original_counts = expected original and edited_counts = expected edited in
  fun i ->
    let s, counts =
      if i land 1 = 0 then (original, original_counts)
      else (edited, edited_counts)
    in
    let c = trial_check mode s in
    latest := Some c;
    if counts <> (Check.declarations c, Check.remaining_steps c) then
      failwith "checking result";
    measured_hits := Check.eval_hits c

let jit_trial workload iterations =
  let measured_hits = ref (0, 0) in
  let latest = ref None in
  let projections = ref None in
  let operation =
    match workload with
    | "multiply" | "selector" | "chain" -> closed_trial workload
    | "prepare" | "reuse" | "interpret" | "lookup" | "known" ->
        indexed_trial workload
    | "nat-shared" | "nat-literal" | "nat-split" | "nat-offsets"
    | "nat-distinct" | "nat-branches" | "nat-frame" | "nat-frame-source" ->
        known_natural_trial workload
    | "scalar-source" | "scalar-batch" -> scalar_trial workload
    | "vector-prepare" | "vector-reuse" | "vector-tail" | "vector-head"
    | "vector-source" ->
        vector_trial workload
    | "head-reference" | "head-cached" | "head-native" | "field-reference"
    | "field-projection" ->
        evaluation_trial ~projections workload
    | "reference" | "cached" | "native" ->
        checking_trial ~latest ~measured_hits workload
    | _ -> raise (Arg.Bad "unknown JIT trial")
  in
  operation 0;
  let initial_hits =
    Option.fold ~none:0 ~some:Term.projection_hits !projections
  in
  Gc.full_major ();
  let measured =
    Bench.measure ~iterations (fun count ->
        for i = 1 to count do
          operation i
        done)
  in
  Gc.full_major ();
  let live_words = (Gc.stat ()).live_words in
  ignore (Sys.opaque_identity (operation, latest));
  let hits, native =
    match !projections with
    | Some core -> (Term.projection_hits core - initial_hits, 0)
    | None -> !measured_hits
  in
  Printf.printf "%s,%d,%Ld,%.0f,%d,%d,%d\n" workload iterations measured.wall_ns
    measured.allocated_bytes live_words hits native

let () =
  let module LspIo = Lsp_io in
  let module JsonRpc = Json_rpc in
  try
    match Array.to_list Sys.argv with
    | [ _; "--help" ] -> print_endline usage
    | [ _; "jit-trial"; workload; iterations ] ->
        jit_trial workload (positive "iterations" (int_of_string iterations))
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
