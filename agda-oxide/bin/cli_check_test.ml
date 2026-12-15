let equal_int, equal_string, require = Test.(equal_int, equal_string, require)

let register ~console it =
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
         --allow-unsolved-metas")
