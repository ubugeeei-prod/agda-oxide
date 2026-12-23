module Cli = Agx_cli.Cli
module Io = Agx_cli.Cli_io

let describe, equal_int, equal_string = Test.(describe, equal_int, equal_string)
let fail, require, assert_eq = Test.(fail, require, assert_eq)

let () =
  describe "CLI I/O" @@ fun it ->
  (* A plain, non-terminal console that only writes. *)
  let console write : Io.console =
    {
      write;
      flush = (fun _ -> ());
      stderr_is_terminal = (fun () -> false);
      use_binary_streams = (fun () -> ());
      serve_lsp = (fun _ -> fail "unexpected LSP session");
      link = (fun ~output:_ _ -> fail "unexpected link");
      write_files = (fun _ -> fail "unexpected file write");
      clean = (fun ~dry_run:_ -> fail "unexpected clean");
      make_directories = (fun _ -> fail "unexpected directory");
      remove_entry = (fun _ -> fail "unexpected removal");
      run_process = (fun _ -> fail "unexpected process");
      exchange_lsp = (fun _ _ -> fail "unexpected language server");
    }
  in
  it
    "should write an ES module and its declarations, listing an imported \
     foreign binding as trusted" (fun () ->
      let files =
        [
          ( "app.agda",
            "module app where\n\
             open import Agda.Builtin.String using (String)\n\
             open import ffi using (shout)\n\
             greeting : String\n\
             greeting = shout \"hi\"\n" );
          ( "ffi.agda",
            "module ffi where\n\
             open import Agda.Builtin.String using (String)\n\
             postulate shout : String → String\n\
             {-# COMPILE JS shout = s => s.toUpperCase() #-}\n" );
          ( "bad.agda",
            "module bad where\n\
             open import Agda.Builtin.Nat using (Nat)\n\
             one : Nat\n\
             one = 1\n\
             {-# COMPILE JS one = 2 #-}\n" );
        ]
      in
      let read : type a. a Io.input -> limit:int -> (a, Io.read_error) result =
       fun input ~limit:_ ->
        match input with
        | Io.File path -> (
            match List.assoc_opt path files with
            | Some text -> Ok (Source.of_string text)
            | None -> Error (Io.Io_error "missing in-memory file"))
        | Io.Import path -> (
            (* Imports resolve below the root's directory, [.]. *)
            match List.assoc_opt (Filename.basename path) files with
            | Some text when Filename.dirname path = "." ->
                Ok (Some (Source.of_string text))
            | _ -> Ok None)
        | Io.Stdin | Io.Directory _ | Io.Canonical_directory _
        | Io.Environment _ | Io.Executable | Io.Entry _ ->
            Error (Io.Io_error "unexpected host read")
        | Io.Subdirectories _ -> Error (Io.Io_error "unexpected read")
      in
      let build file =
        let written = ref [] and err = Buffer.create 64 in
        let console =
          {
            (console (fun stream text ->
                 if stream = Io.Stderr then Buffer.add_string err text))
            with
            write_files =
              (fun files ->
                written := files;
                Ok ());
          }
        in
        let status =
          Cli.run ~reader:{ read } ~console
            [|
              "ag2o";
              "build";
              "--target";
              "js";
              "--no-libraries";
              "-o";
              "out.mjs";
              file;
            |]
        in
        (status, !written, Buffer.contents err)
      in
      let status, written, err = build "app.agda" in
      if status <> 0 then fail err;
      assert_eq ~expected:[ "out.mjs"; "out.d.mts" ] (List.map fst written);
      let javascript = List.assoc "out.mjs" written in
      require
        (Test.contains javascript "// Trusted foreign bindings: ffi.shout.")
        "the header lists the binding";
      require
        (Test.contains javascript "((s => s.toUpperCase()))(\"hi\")")
        "the binding is applied";
      require
        (Test.contains
           (List.assoc "out.d.mts" written)
           "export declare const greeting: string;")
        "the declaration types the export";
      let status, written, err = build "bad.agda" in
      equal_int ~expected:1 status;
      assert_eq ~expected:[] written;
      require
        (Test.contains err "COMPILE JS may bind only a postulate, not bad.one")
        err);
  it
    "should check an in-memory import with the same limits and order in \
     parallel" (fun () ->
      let root = Filename.concat "virtual" "Root.agda" in
      let other = Filename.concat "virtual" "Other.agda" in
      let dependency = Filename.concat "include" "Dependency.agda" in
      let fallback = Filename.concat "fallback" "Dependency.agda" in
      let imported = "module Dependency where\nU : Set₁\nU = Set\n" in
      let files =
        [
          (root, "module Root where\nimport Dependency\n");
          (other, "module Other where\n");
          (dependency, imported);
          (fallback, "module Dependency where\nbad :\n");
        ]
      in
      let read : type a. a Io.input -> limit:int -> (a, Io.read_error) result =
       fun input ~limit ->
        let source text =
          if String.length text > limit then Error Io.Input_limit
          else Ok (Source.of_string text)
        in
        match input with
        | Io.Stdin -> Error (Io.Io_error "unexpected standard input")
        | Io.File path -> (
            match List.assoc_opt path files with
            | Some text -> source text
            | None -> Error (Io.Io_error "missing in-memory file"))
        | Io.Import path -> (
            match List.assoc_opt path files with
            | Some text -> Result.map Option.some (source text)
            | None -> Ok None)
        | Io.Canonical_directory path -> Ok (Some path)
        | Io.Directory _ -> Ok None
        | Io.Environment _ | Io.Executable | Io.Entry _ ->
            Error (Io.Io_error "unexpected host read")
        | Io.Subdirectories _ -> Ok []
      in
      let run jobs limit =
        let out = Buffer.create 128 and err = Buffer.create 128 in
        let console =
          console (fun stream text ->
              Buffer.add_string
                (match stream with Io.Stdout -> out | Io.Stderr -> err)
                text)
        in
        let status =
          Cli.run ~reader:{ read } ~console
            [|
              "ag2o";
              "check";
              "--jobs";
              jobs;
              "--max-bytes";
              string_of_int limit;
              "--include";
              "include";
              "--include";
              "fallback";
              other;
              root;
            |]
        in
        (status, Buffer.contents out, Buffer.contents err)
      in
      let checked path = Printf.sprintf "checked %s (0 definitions)\n" path in
      List.iter
        (fun jobs ->
          let exact = String.length imported in
          let status, out, err = run jobs exact in
          equal_int ~expected:0 status;
          equal_string ~expected:(checked other ^ checked root) out;
          equal_string ~expected:"" err;
          let status, out, err = run jobs (exact - 1) in
          equal_int ~expected:3 status;
          equal_string ~expected:(checked other) out;
          equal_string
            ~expected:(dependency ^ ": resource: source byte budget exhausted\n")
            err)
        [ "1"; "2" ]);
  Cli_check_test.register ~console it;
  it "should report an output failure as an I/O error" (fun () ->
      let reader : Io.reader =
        { read = (fun _ ~limit:_ -> failwith "unexpected read") }
      in
      let err = Buffer.create 32 in
      let console =
        console (fun stream text ->
            match stream with
            | Io.Stdout -> raise (Sys_error "output closed")
            | Io.Stderr -> Buffer.add_string err text)
      in
      let status = Cli.run ~reader ~console [| "ag2o"; "--version" |] in
      equal_int ~expected:4 status;
      equal_string ~expected:"ag2o: io: output closed\n" (Buffer.contents err));
  it "should preserve UTF-8 while bounding an I/O failure to one line"
    (fun () ->
      let visible = "read\n\127" ^ String.make 4089 'x' in
      let reader : Io.reader =
        {
          read =
            (fun _ ~limit:_ -> Error (Io.Io_error (visible ^ "猫discarded")));
        }
      in
      let err = Buffer.create 128 in
      let console =
        console (fun stream text ->
            match stream with
            | Io.Stdout -> fail "I/O failure produced output"
            | Io.Stderr -> Buffer.add_string err text)
      in
      let status = Cli.run ~reader ~console [| "ag2o"; "check"; "bad.agda" |] in
      equal_int ~expected:4 status;
      equal_string
        ~expected:("bad.agda: io: read??" ^ String.make 4089 'x' ^ "\n")
        (Buffer.contents err));
  it "should widen the major heap only for one-shot checks without an override"
    (fun () ->
      let overhead ?runtime_parameters words =
        Cli.batch_space_overhead
          (Array.of_list ("ag2o" :: words))
          ~runtime_parameters
      in
      let widened = overhead [ "check"; "A.agda" ] in
      require (Option.is_some widened) "check kept the runtime default";
      List.iter
        (fun words ->
          assert_eq ~expected:widened (overhead words);
          assert_eq ~expected:widened
            (overhead ~runtime_parameters:"v=0x2000,s=256k" words))
        [
          [ "prove"; "A.agda" ];
          [ "run"; "A.agda" ];
          [ "build"; "-o"; "a"; "A.agda" ];
          [ "build"; "object"; "A.agda" ];
          [ "dump"; "hir"; "A.agda" ];
          [ "dump"; "clif"; "A.agda" ];
        ];
      List.iter
        (fun words -> assert_eq ~expected:None (overhead words))
        [
          [ "lsp" ];
          [ "fmt"; "A.agda" ];
          [ "lint"; "A.agda" ];
          [ "dump"; "lossless"; "A.agda" ];
          [ "--version" ];
          [];
        ];
      List.iter
        (fun runtime_parameters ->
          assert_eq ~expected:None
            (overhead ~runtime_parameters [ "check"; "A.agda" ]))
        [ "o=80"; "s=256k,o=320"; "v=0x2000,o=90,b" ]);
  it "should widen minor heaps only for more than sixteen workers" (fun () ->
      let widened ?runtime_parameters workers =
        Option.is_some (Cli.worker_minor_heap ~workers ~runtime_parameters)
      in
      List.iter
        (fun workers -> assert_eq ~expected:false (widened workers))
        [ 1; 8; 16 ];
      List.iter
        (fun runtime_parameters ->
          assert_eq ~expected:true (widened ?runtime_parameters 17))
        [ None; Some "v=0x400,o=80" ];
      List.iter
        (fun runtime_parameters ->
          assert_eq ~expected:false (widened ~runtime_parameters 32))
        [ "s=1M"; "o=80,s=256k" ]);
  it "should lower the overhead once the major heap is large" (fun () ->
      let watch = Cli.space_overhead_watch () in
      let lowered heap_words = Cli.lowered_space_overhead watch ~heap_words in
      let large = 8 * 1024 * 1024 in
      assert_eq ~expected:None (lowered 0);
      assert_eq ~expected:None (lowered large);
      let widened =
        Cli.batch_space_overhead
          [| "ag2o"; "check"; "A.agda" |]
          ~runtime_parameters:None
      in
      (match (lowered (large + 1), widened) with
      | Some lowered, Some widened ->
          require (lowered < widened) "a large heap kept the widened overhead"
      | _ -> fail "a large heap or a check chose no overhead");
      (* The switch happens once, even if the heap stays large. *)
      assert_eq ~expected:None (lowered (large + 1)));
  Cli_request_test.register ~console it
