let describe, equal_int, equal_string = Test.(describe, equal_int, equal_string)
let fail, require, assert_eq = Test.(fail, require, assert_eq)

let () =
  describe "CLI I/O" @@ fun it ->
  (* A plain, non-terminal console that only writes. *)
  let console write =
    {
      Agx_cli.Cli_io.write;
      Agx_cli.Cli_io.flush = (fun _ -> ());
      Agx_cli.Cli_io.stderr_is_terminal = (fun () -> false);
      Agx_cli.Cli_io.use_binary_streams = (fun () -> ());
      Agx_cli.Cli_io.serve_lsp = (fun _ -> fail "unexpected LSP session");
      Agx_cli.Cli_io.link = (fun ~output:_ _ -> fail "unexpected link");
      Agx_cli.Cli_io.write_files = (fun _ -> fail "unexpected file write");
      Agx_cli.Cli_io.clean = (fun ~dry_run:_ -> fail "unexpected clean");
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
      let read : type a.
          a Agx_cli.Cli_io.input ->
          limit:int ->
          (a, Agx_cli.Cli_io.read_error) result =
       fun input ~limit:_ ->
        match input with
        | Agx_cli.Cli_io.File path -> (
            match List.assoc_opt path files with
            | Some text -> Ok (Source.of_string text)
            | None -> Error (Agx_cli.Cli_io.Io_error "missing in-memory file"))
        | Agx_cli.Cli_io.Import path -> (
            (* Imports resolve below the root's directory, [.]. *)
            match List.assoc_opt (Filename.basename path) files with
            | Some text when Filename.dirname path = "." ->
                Ok (Some (Source.of_string text))
            | _ -> Ok None)
        | Agx_cli.Cli_io.Stdin | Agx_cli.Cli_io.Directory _
        | Agx_cli.Cli_io.Canonical_directory _ | Agx_cli.Cli_io.Subdirectories _
          ->
            Error (Agx_cli.Cli_io.Io_error "unexpected read")
      in
      let build file =
        let written = ref [] and err = Buffer.create 64 in
        let console =
          {
            (console (fun stream text ->
                 if stream = Agx_cli.Cli_io.Stderr then
                   Buffer.add_string err text))
            with
            Agx_cli.Cli_io.write_files =
              (fun files ->
                written := files;
                Ok ());
          }
        in
        let status =
          Agx_cli.Cli.run ~reader:{ Agx_cli.Cli_io.read } ~console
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
      let read : type a.
          a Agx_cli.Cli_io.input ->
          limit:int ->
          (a, Agx_cli.Cli_io.read_error) result =
       fun input ~limit ->
        let source text =
          if String.length text > limit then Error Agx_cli.Cli_io.Input_limit
          else Ok (Source.of_string text)
        in
        match input with
        | Agx_cli.Cli_io.Stdin ->
            Error (Agx_cli.Cli_io.Io_error "unexpected standard input")
        | Agx_cli.Cli_io.File path -> (
            match List.assoc_opt path files with
            | Some text -> source text
            | None -> Error (Agx_cli.Cli_io.Io_error "missing in-memory file"))
        | Agx_cli.Cli_io.Import path -> (
            match List.assoc_opt path files with
            | Some text -> Result.map Option.some (source text)
            | None -> Ok None)
        | Agx_cli.Cli_io.Canonical_directory path -> Ok (Some path)
        | Agx_cli.Cli_io.Directory _ -> Ok None
        | Agx_cli.Cli_io.Subdirectories _ -> Ok []
      in
      let run jobs limit =
        let out = Buffer.create 128 and err = Buffer.create 128 in
        let console =
          console (fun stream text ->
              Buffer.add_string
                (match stream with
                | Agx_cli.Cli_io.Stdout -> out
                | Agx_cli.Cli_io.Stderr -> err)
                text)
        in
        let status =
          Agx_cli.Cli.run ~reader:{ Agx_cli.Cli_io.read } ~console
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
  it "should fold each root's numerals by its own builtins in one invocation"
    (fun () ->
      (* Each root imports the same module first, so later roots restore its
         checked image. The two kinds of root bind NATURAL differently, and a
         numeral folded by the other binding would make [pred 3] zero. *)
      let common =
        "module Common where\n"
        ^ String.concat ""
            (List.init 256 (fun i ->
                 Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i))
      in
      let own =
        "module Own where\n\
         data N : Set where\n\
        \  suc : N → N\n\
        \  zero : N\n\
         {-# BUILTIN NATURAL N #-}\n"
      in
      let root name ~own =
        let nat, import =
          if own then ("N", "Own") else ("Nat", "Agda.Builtin.Nat")
        in
        ( name ^ ".agda",
          Printf.sprintf
            "module %s where\n\
             open import Common\n\
             open import %s\n\
             open import Agda.Builtin.Equality\n\
             pred : %s → %s\n\
             pred zero = zero\n\
             pred (suc n) = n\n\
             three : pred 3 ≡ 2\n\
             three = refl\n"
            name import nat nat )
      in
      let roots =
        List.init 6 (fun index ->
            if index mod 2 = 0 then root ("Own" ^ string_of_int index) ~own:true
            else root ("Builtin" ^ string_of_int index) ~own:false)
      in
      let files =
        (Filename.concat "include" "Common.agda", common)
        :: (Filename.concat "include" "Own.agda", own)
        :: roots
      in
      let read : type a.
          a Agx_cli.Cli_io.input ->
          limit:int ->
          (a, Agx_cli.Cli_io.read_error) result =
       fun input ~limit:_ ->
        match input with
        | Agx_cli.Cli_io.Stdin ->
            Error (Agx_cli.Cli_io.Io_error "unexpected standard input")
        | Agx_cli.Cli_io.File path -> (
            match List.assoc_opt path files with
            | Some text -> Ok (Source.of_string text)
            | None -> Error (Agx_cli.Cli_io.Io_error "missing in-memory file"))
        | Agx_cli.Cli_io.Import path ->
            Ok (Option.map Source.of_string (List.assoc_opt path files))
        | Agx_cli.Cli_io.Canonical_directory path -> Ok (Some path)
        | Agx_cli.Cli_io.Directory _ -> Ok None
        | Agx_cli.Cli_io.Subdirectories _ -> Ok []
      in
      List.iter
        (fun jobs ->
          let out = Buffer.create 128 and err = Buffer.create 128 in
          let console =
            console (fun stream text ->
                Buffer.add_string
                  (match stream with
                  | Agx_cli.Cli_io.Stdout -> out
                  | Agx_cli.Cli_io.Stderr -> err)
                  text)
          in
          let status =
            Agx_cli.Cli.run ~reader:{ Agx_cli.Cli_io.read } ~console
              (Array.of_list
                 ([ "ag2o"; "check"; "--jobs"; jobs; "--include"; "include" ]
                 @ List.map fst roots))
          in
          equal_string ~expected:"" (Buffer.contents err);
          equal_int ~expected:0 status;
          equal_string
            ~expected:
              (String.concat ""
                 (List.map
                    (fun (path, _) ->
                      Printf.sprintf "checked %s (2 definitions)\n" path)
                    roots))
            (Buffer.contents out))
        [ "1"; "4" ]);
  it "should keep imported opaque definitions sealed in every root" (fun () ->
      (* Each root unfolds [hidden] in its own block, then searches an
         instance of [T 2]. Outside the block only [two] fits; were [hidden]
         still disclosed, [mine] would fit too and the search would be
         ambiguous, as pinned Agda 2.8.0 reports inside the block. Later
         roots restore [Sealed] from the checked image of an earlier one. *)
      (* Enough kernel work for a checked image of [Sealed] to be kept. *)
      let sealed =
        "module Sealed where\n\
         open import Agda.Builtin.Nat\n\
         opaque\n\
        \  hidden : Nat\n\
        \  hidden = 2\n"
        ^ String.concat ""
            (List.init 256 (fun i ->
                 Printf.sprintf "f%d : (A : Set) → A → A\nf%d A x = x\n" i i))
      in
      let root name =
        ( name ^ ".agda",
          Printf.sprintf
            "module %s where\n\
             open import Agda.Builtin.Equality\n\
             open import Agda.Builtin.Nat\n\
             open import Sealed\n\
             opaque\n\
            \  unfolding hidden\n\
            \  unfolded : hidden ≡ 2\n\
            \  unfolded = refl\n\
             data T : Nat → Set where\n\
            \  this that : (n : Nat) → T n\n\
             instance\n\
            \  two : T 2\n\
            \  two = this 2\n\
            \  mine : T hidden\n\
            \  mine = that hidden\n\
             get : {n : Nat} → {{T n}} → T n\n\
             get {{t}} = t\n\
             picked : T 2\n\
             picked = get\n"
            name )
      in
      let roots =
        List.init 4 (fun index -> root ("Pick" ^ string_of_int index))
      in
      let files = (Filename.concat "include" "Sealed.agda", sealed) :: roots in
      let read : type a.
          a Agx_cli.Cli_io.input ->
          limit:int ->
          (a, Agx_cli.Cli_io.read_error) result =
       fun input ~limit:_ ->
        match input with
        | Agx_cli.Cli_io.Stdin ->
            Error (Agx_cli.Cli_io.Io_error "unexpected standard input")
        | Agx_cli.Cli_io.File path -> (
            match List.assoc_opt path files with
            | Some text -> Ok (Source.of_string text)
            | None -> Error (Agx_cli.Cli_io.Io_error "missing in-memory file"))
        | Agx_cli.Cli_io.Import path ->
            Ok (Option.map Source.of_string (List.assoc_opt path files))
        | Agx_cli.Cli_io.Canonical_directory path -> Ok (Some path)
        | Agx_cli.Cli_io.Directory _ -> Ok None
        | Agx_cli.Cli_io.Subdirectories _ -> Ok []
      in
      List.iter
        (fun jobs ->
          let out = Buffer.create 128 and err = Buffer.create 128 in
          let console =
            console (fun stream text ->
                Buffer.add_string
                  (match stream with
                  | Agx_cli.Cli_io.Stdout -> out
                  | Agx_cli.Cli_io.Stderr -> err)
                  text)
          in
          let status =
            Agx_cli.Cli.run ~reader:{ Agx_cli.Cli_io.read } ~console
              (Array.of_list
                 ([ "ag2o"; "check"; "--jobs"; jobs; "--include"; "include" ]
                 @ List.map fst roots))
          in
          equal_string ~expected:"" (Buffer.contents err);
          equal_int ~expected:0 status;
          equal_string
            ~expected:
              (String.concat ""
                 (List.map
                    (fun (path, _) ->
                      Printf.sprintf "checked %s (8 definitions)\n" path)
                    roots))
            (Buffer.contents out))
        [ "1"; "4" ]);
  it "should apply the library file that owns each module" (fun () ->
      let files =
        [
          ("/p/p.agda-lib", "name: p\ninclude: src other\nflags: --safe\n");
          ("/p/src/Root.agda", "module Root where\nopen import Dep\n");
          ("/p/other/Dep.agda", "module Dep where\npostulate x : Set\n");
          ("/q/A/q.agda-lib", "name: q\n");
          ("/q/A/B.agda", "module A.B where\n");
          ("/r/a.agda-lib", "name: a\n");
          ("/r/b.agda-lib", "name: b\n");
          ("/r/R.agda", "module R where\n");
          ("/s/s.agda-lib", "  x\n");
          ("/s/S.agda", "module S where\n");
          ("/t/T.agda", "module T where\n");
          ("/u/u.agda-lib", "flags: --no-such-option\n");
          ("/u/U.agda", "module U where\n");
          ("/v/v.agda-lib", "flags: --rewriting\n");
          ( "/v/V.agda",
            {|module V where
open import Agda.Builtin.Equality
open import Agda.Builtin.Nat

postulate
  f : Nat → Nat
  f-id : (n : Nat) → f n ≡ n

{-# BUILTIN REWRITE _≡_ #-}
{-# REWRITE f-id #-}

test : f 0 ≡ 0
test = refl
|}
          );
          ("/w/w.agda-lib", "flags: --without-K --overlapping-instances\n");
          ("/w/W.agda", "module W where\n");
          ("/ws/app/app.agda-lib", "name: app\ninclude: .\ndepend: base\n");
          ( "/ws/app/App.agda",
            "module App where\nopen import Base\nc : B\nc = b\n" );
          ("/ws/base/base.agda-lib", "name: base-1.0\ninclude: src\n");
          ( "/ws/base/src/Base.agda",
            "module Base where\ndata B : Set where\n  b : B\n" );
          ("/ws/bad/bad.agda-lib", "depend: missing\n");
          ("/ws/bad/Bad.agda", "module Bad where\n");
        ]
      in
      let directories =
        [
          ("/p", (None, [ "p.agda-lib" ]));
          ("/p/src", (Some "/p", []));
          ("/p/other", (Some "/p", []));
          ("/q/A", (Some "/q", [ "q.agda-lib" ]));
          ("/r", (None, [ "a.agda-lib"; "b.agda-lib" ]));
          ("/s", (None, [ "s.agda-lib" ]));
          ("/t", (None, [ "t.agda-lib" ]));
          ("/u", (None, [ "u.agda-lib" ]));
          ("/v", (None, [ "v.agda-lib" ]));
          ("/w", (Some "/", [ "w.agda-lib" ]));
          ("/ws", (None, []));
          ("/ws/app", (Some "/ws", [ "app.agda-lib" ]));
          ("/ws/base", (Some "/ws", [ "base.agda-lib" ]));
          ("/ws/base/src", (Some "/ws/base", []));
          ("/ws/bad", (Some "/ws", [ "bad.agda-lib" ]));
        ]
      in
      let read : type a.
          a Agx_cli.Cli_io.input ->
          limit:int ->
          (a, Agx_cli.Cli_io.read_error) result =
       fun input ~limit:_ ->
        match input with
        | Agx_cli.Cli_io.Stdin ->
            Error (Agx_cli.Cli_io.Io_error "unexpected standard input")
        | Agx_cli.Cli_io.File path -> (
            match List.assoc_opt path files with
            | Some text -> Ok (Source.of_string text)
            | None -> Error (Agx_cli.Cli_io.Io_error "missing in-memory file"))
        | Agx_cli.Cli_io.Import path ->
            Ok (Option.map Source.of_string (List.assoc_opt path files))
        | Agx_cli.Cli_io.Canonical_directory path -> Ok (Some path)
        | Agx_cli.Cli_io.Directory path ->
            Ok
              (Option.map
                 (fun (parent, library_files) ->
                   { Agda_lib.path; parent; library_files })
                 (List.assoc_opt path directories))
        | Agx_cli.Cli_io.Subdirectories path ->
            Ok
              (List.filter_map
                 (fun (directory, _) ->
                   if String.equal (Filename.dirname directory) path then
                     Some (Filename.basename directory)
                   else None)
                 directories)
      in
      let check arguments =
        let out = Buffer.create 128 and err = Buffer.create 128 in
        let console =
          console (fun stream text ->
              Buffer.add_string
                (match stream with
                | Agx_cli.Cli_io.Stdout -> out
                | Agx_cli.Cli_io.Stderr -> err)
                text)
        in
        let status =
          Agx_cli.Cli.run ~reader:{ Agx_cli.Cli_io.read } ~console
            (Array.of_list
               ([
                  "ag2o";
                  "check";
                  "--diagnostics";
                  "compact";
                  "--color";
                  "never";
                ]
               @ arguments))
        in
        (status, Buffer.contents out ^ Buffer.contents err)
      in
      let rejects arguments fragment =
        let status, output = check arguments in
        equal_int ~expected:1 status;
        require (Test.contains output fragment) output
      in
      (* The import is found through the library's include directory and is
         checked with the library's --safe. *)
      rejects [ "/p/src/Root.agda" ] "postulates are not allowed with --safe";
      let status, output =
        check [ "--no-libraries"; "--include"; "/p/other"; "/p/src/Root.agda" ]
      in
      equal_int ~expected:0 status;
      equal_string ~expected:"checked /p/src/Root.agda (0 definitions)\n" output;
      rejects [ "/q/A/B.agda" ] "[LibTooFarDown] An .agda-lib file for A.B";
      rejects [ "/r/R.agda" ] "may contain only one .agda-lib file";
      rejects [ "/s/S.agda" ] "[LibraryError] /s/s.agda-lib:1: Missing field";
      rejects [ "/t/T.agda" ] "Failed to read library file /t/t.agda-lib.";
      rejects [ "/u/U.agda" ] "[OptionError] /u/u.agda-lib: ";
      let status, output = check [ "/v/V.agda" ] in
      equal_int ~expected:0 status;
      require (Test.contains output "checked /v/V.agda") output;
      rejects [ "--no-libraries"; "/v/V.agda" ] "[NeedOptionRewriting]";
      let status, output = check [ "/w/W.agda" ] in
      equal_int ~expected:0 status;
      require
        (Test.contains output "Option --overlapping-instances is deprecated")
        output;
      (* A [depend] field names a library beside the importing one, here
         by its unversioned name, and adds its include directories. *)
      let status, output = check [ "/ws/app/App.agda" ] in
      equal_int ~expected:0 status;
      require (Test.contains output "checked /ws/app/App.agda") output;
      (* A library that is not beside it is left to [--include], as Agda
         may find it in its libraries file. *)
      let status, _ = check [ "/ws/bad/Bad.agda" ] in
      equal_int ~expected:0 status;
      (* The same library file is read once for several modules. *)
      let status, _ = check [ "--jobs"; "1"; "/w/W.agda"; "/w/W.agda" ] in
      equal_int ~expected:0 status);
  it "should check an import from another library by each module's own options"
    (fun () ->
      (* Root.agda belongs to /c/c.agda-lib, which includes the directory of a
         second library, /c/b/b.agda-lib, that owns Dep.agda. Each case gives
         the flags of the two libraries, the pragma of Dep.agda, and the
         verdict of pinned Agda 2.8.0 on the same files. *)
      let check (root_flags, dep_flags, dep_pragma) =
        let files =
          [
            ("/c/c.agda-lib", "name: c\ninclude: a b\n" ^ root_flags);
            ("/c/a/Root.agda", "module Root where\nopen import Dep\n");
            ("/c/b/b.agda-lib", "name: b\n" ^ dep_flags);
            ("/c/b/Dep.agda", dep_pragma ^ "module Dep where\n");
          ]
        in
        let directories =
          [
            ("/c", (None, [ "c.agda-lib" ]));
            ("/c/a", (Some "/c", []));
            ("/c/b", (Some "/c", [ "b.agda-lib" ]));
          ]
        in
        let read : type a.
            a Agx_cli.Cli_io.input ->
            limit:int ->
            (a, Agx_cli.Cli_io.read_error) result =
         fun input ~limit:_ ->
          match input with
          | Agx_cli.Cli_io.Stdin ->
              Error (Agx_cli.Cli_io.Io_error "unexpected standard input")
          | Agx_cli.Cli_io.File path -> (
              match List.assoc_opt path files with
              | Some text -> Ok (Source.of_string text)
              | None -> Error (Agx_cli.Cli_io.Io_error "missing in-memory file")
              )
          | Agx_cli.Cli_io.Import path ->
              Ok (Option.map Source.of_string (List.assoc_opt path files))
          | Agx_cli.Cli_io.Canonical_directory path -> Ok (Some path)
          | Agx_cli.Cli_io.Directory path ->
              Ok
                (Option.map
                   (fun (parent, library_files) ->
                     { Agda_lib.path; parent; library_files })
                   (List.assoc_opt path directories))
          | Agx_cli.Cli_io.Subdirectories _ -> Ok []
        in
        let out = Buffer.create 128 in
        let console = console (fun _ text -> Buffer.add_string out text) in
        let status =
          Agx_cli.Cli.run ~reader:{ Agx_cli.Cli_io.read } ~console
            [|
              "ag2o";
              "check";
              "--diagnostics";
              "compact";
              "--color";
              "never";
              "/c/a/Root.agda";
            |]
        in
        (status, Buffer.contents out)
      in
      let accepts case =
        let status, output = check case in
        equal_string ~expected:"checked /c/a/Root.agda (0 definitions)\n" output;
        equal_int ~expected:0 status
      in
      let rejects case fragment =
        let status, output = check case in
        require (Test.contains output fragment) output;
        equal_int ~expected:1 status
      in
      let safe = "flags: --safe\n" and prop = "flags: --prop\n" in
      rejects (safe, "", "")
        "[CoInfectiveImport] Importing module Dep not using the --safe flag";
      accepts (safe, safe, "");
      accepts ("", safe, "");
      (* Dep's own pragma supplies what its library leaves out. *)
      accepts (safe, "", "{-# OPTIONS --safe #-}\n");
      rejects ("", prop, "")
        "[InfectiveImport] Importing module Dep using the --prop flag";
      accepts (prop, "", "");
      (* Dep's pragma comes after its library's flags and takes --prop back. *)
      accepts ("", prop, "{-# OPTIONS --no-prop #-}\n");
      rejects
        ( "flags: --without-K\n",
          "flags: --without-K\n",
          "{-# OPTIONS --with-K #-}\n" )
        "[CoInfectiveImport] Importing module Dep not using the --without-K";
      (* --safe is checked after the flags and after each pragma, in either
         order. *)
      rejects
        ("", safe, "{-# OPTIONS --allow-unsolved-metas #-}\n")
        "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragma \
         --allow-unsolved-metas";
      rejects
        ("", "flags: --allow-unsolved-metas\n", "{-# OPTIONS --safe #-}\n")
        "[SafeFlagPragma] The --safe mode does not allow OPTIONS pragma \
         --allow-unsolved-metas");
  it "should report an output failure as an I/O error" (fun () ->
      let reader =
        { Agx_cli.Cli_io.read = (fun _ ~limit:_ -> failwith "unexpected read") }
      in
      let err = Buffer.create 32 in
      let console =
        console (fun stream text ->
            match stream with
            | Agx_cli.Cli_io.Stdout -> raise (Sys_error "output closed")
            | Agx_cli.Cli_io.Stderr -> Buffer.add_string err text)
      in
      let status = Agx_cli.Cli.run ~reader ~console [| "ag2o"; "--version" |] in
      equal_int ~expected:4 status;
      equal_string ~expected:"ag2o: io: output closed\n" (Buffer.contents err));
  it "should preserve UTF-8 while bounding an I/O failure to one line"
    (fun () ->
      let visible = "read\n\127" ^ String.make 4089 'x' in
      let reader =
        {
          Agx_cli.Cli_io.read =
            (fun _ ~limit:_ ->
              Error (Agx_cli.Cli_io.Io_error (visible ^ "猫discarded")));
        }
      in
      let err = Buffer.create 128 in
      let console =
        console (fun stream text ->
            match stream with
            | Agx_cli.Cli_io.Stdout -> fail "I/O failure produced output"
            | Agx_cli.Cli_io.Stderr -> Buffer.add_string err text)
      in
      let status =
        Agx_cli.Cli.run ~reader ~console [| "ag2o"; "check"; "bad.agda" |]
      in
      equal_int ~expected:4 status;
      equal_string
        ~expected:("bad.agda: io: read??" ^ String.make 4089 'x' ^ "\n")
        (Buffer.contents err));
  it "should widen the major heap only for one-shot checks without an override"
    (fun () ->
      let overhead ?runtime_parameters words =
        Agx_cli.Cli.batch_space_overhead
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
  it "should lower the overhead once the major heap is large" (fun () ->
      let watch = Agx_cli.Cli.space_overhead_watch () in
      let lowered heap_words =
        Agx_cli.Cli.lowered_space_overhead watch ~heap_words
      in
      let large = 8 * 1024 * 1024 in
      assert_eq ~expected:None (lowered 0);
      assert_eq ~expected:None (lowered large);
      let widened =
        Agx_cli.Cli.batch_space_overhead
          [| "ag2o"; "check"; "A.agda" |]
          ~runtime_parameters:None
      in
      (match (lowered (large + 1), widened) with
      | Some lowered, Some widened ->
          require (lowered < widened) "a large heap kept the widened overhead"
      | _ -> fail "a large heap or a check chose no overhead");
      (* The switch happens once, even if the heap stays large. *)
      assert_eq ~expected:None (lowered (large + 1)))
