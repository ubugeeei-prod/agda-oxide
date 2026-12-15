let describe, assert_eq = Test.(describe, assert_eq)
let require, raises = Test.(require, raises)

let () =
  describe "mirror" @@ fun it ->
  let read path = In_channel.with_open_bin path In_channel.input_all in
  let write path text =
    Out_channel.with_open_bin path (fun channel -> output_string channel text)
  in
  let with_repository files action =
    Exec.with_directory (fun root ->
        Exec.in_directory root (fun () ->
            let git = Exec.run [ "git"; "init"; "--quiet" ] in
            require (git.status = Exec.Exited 0) git.stderr;
            List.iter
              (fun (path, contents) ->
                if not (Sys.file_exists (Filename.dirname path)) then
                  Sys.mkdir (Filename.dirname path) 0o755;
                write path contents)
              files;
            action ()))
  in
  let file ?(path = "a.ml") text regions =
    {
      Mirror.path;
      text;
      regions =
        List.map (fun (id, start, stop) -> { Mirror.id; start; stop }) regions;
    }
  in
  let region = assert_eq ~show:(Option.fold ~none:"none" ~some:string_of_int) in

  it "should blame the innermost region around a position" (fun () ->
      let nested = file "let f x = (a (b c))\n" [ (1, 10, 19); (2, 13, 18) ] in
      region ~expected:(Some 2) (Mirror.region_at nested ~line:1 ~column:14);
      region ~expected:(Some 2) (Mirror.region_at nested ~line:1 ~column:13);
      region ~expected:(Some 1) (Mirror.region_at nested ~line:1 ~column:18);
      region ~expected:(Some 1) (Mirror.region_at nested ~line:1 ~column:10));
  it "should keep the first of two regions of one width" (fun () ->
      let same = file "let f x = (a b)\n" [ (4, 10, 15); (9, 10, 15) ] in
      region ~expected:(Some 4) (Mirror.region_at same ~line:1 ~column:11));
  (* An error may start before the wrapper it is about, at the expression that
     encloses it on the same line. *)
  it "should blame the next region of the line for an earlier position"
    (fun () ->
      let later =
        file "let f x = g (a) (b)\nlet y = (c)\n"
          [ (3, 16, 19); (2, 12, 15); (5, 28, 31) ]
      in
      region ~expected:(Some 2) (Mirror.region_at later ~line:1 ~column:10);
      region ~expected:(Some 3) (Mirror.region_at later ~line:1 ~column:15);
      region ~expected:None (Mirror.region_at later ~line:1 ~column:19);
      region ~expected:(Some 5) (Mirror.region_at later ~line:2 ~column:0));
  it "should blame nothing outside the text" (fun () ->
      let one = file "let a = (b)\n" [ (1, 8, 11) ] in
      region ~expected:None (Mirror.region_at one ~line:2 ~column:0);
      region ~expected:None (Mirror.region_at one ~line:3 ~column:0);
      region ~expected:None
        (Mirror.region_at (file "let a = b\n" []) ~line:1 ~column:8));
  it "should locate errors and no warnings in a build's output" (fun () ->
      let output =
        "File \"lib/a/a.ml\", line 4, characters 2-9:\n\
         Warning 26 [unused-var]: unused variable x.\n\
         File \"lib/a/a.ml\", lines 75-81, characters 40-79:\n\
         75 | ....\n\
         Error: This expression has type int\n\
         File \"lib/b/b.ml\", line 3, characters 0-5:\n\
         Error: Unbound value y\n\
         File \"lib/c/c.ml\", line 9:\n\
         Error: no characters\n\
         File lib/d/d.ml, line 1, characters 0-1:\n\
         Error: no quotes\n"
      in
      assert_eq ~show:(String.concat " ")
        ~expected:[ "lib/a/a.ml:75:40"; "lib/b/b.ml:3:0" ]
        (List.map
           (fun (location : Mirror.location) ->
             Printf.sprintf "%s:%d:%d" location.file location.line
               location.column)
           (Mirror.errors output));
      assert_eq ~expected:0 (List.length (Mirror.errors "")));
  it "should write a file only when its text differs" (fun () ->
      Exec.with_directory (fun root ->
          Mirror.place ~root "deep/er/a.ml" "one\n";
          let target = Filename.concat root "deep/er/a.ml" in
          assert_eq ~show:Fun.id ~expected:"one\n" (read target);
          Unix.chmod target 0o444;
          Mirror.place ~root "deep/er/a.ml" "one\n";
          raises ~expected:"Sys_error"
            ~matches:(function Sys_error _ -> true | _ -> false)
            (fun () -> Mirror.place ~root "deep/er/a.ml" "two\n");
          Unix.chmod target 0o644;
          Mirror.place ~root "deep/er/a.ml" "two\n";
          assert_eq ~show:Fun.id ~expected:"two\n" (read target)));
  it "should copy tracked and unignored files without allocation checks"
    (fun () ->
      with_repository
        [
          (".gitignore", "ignored.ml\n");
          ("dune-workspace", "(lang dune 3.0)\n");
          ( "lib/dune",
            "(library (name a) (ocamlopt_flags (:standard -zero-alloc-check \
             all)))\n" );
          ("lib/a.ml", "let a = 1\n");
          ("lib/parts.dune", "(:standard -zero-alloc-check all)\n");
          ("ignored.ml", "let b = 2\n");
          ("_build/log", "built\n");
        ]
        (fun () ->
          let add = Exec.run [ "git"; "add"; "lib/dune" ] in
          require (add.status = Exec.Exited 0) add.stderr;
          Mirror.synchronize ~root:"copy";
          assert_eq ~show:Fun.id ~expected:"let a = 1\n" (read "copy/lib/a.ml");
          assert_eq ~show:Fun.id
            ~expected:
              "(library (name a) (ocamlopt_flags (:standard -zero-alloc-check \
               none)))\n"
            (read "copy/lib/dune");
          assert_eq ~show:Fun.id
            ~expected:"(:standard -zero-alloc-check none)\n"
            (read "copy/lib/parts.dune");
          require
            (Test.contains
               (read "copy/dune-workspace")
               "(:standard -zero-alloc-check none)")
            "the workspace still checks allocation";
          require
            (String.starts_with ~prefix:"(lang dune 3.0)\n"
               (read "copy/dune-workspace"))
            "the workspace lost its own text";
          assert_eq ~expected:false (Sys.file_exists "copy/ignored.ml");
          assert_eq ~expected:false (Sys.file_exists "copy/.gitignore");
          assert_eq ~expected:false (Sys.file_exists "copy/_build");
          write "lib/a.ml" "let a = 3\n";
          Mirror.synchronize ~root:"copy";
          assert_eq ~show:Fun.id ~expected:"let a = 3\n" (read "copy/lib/a.ml")));
  it "should link a submodule instead of copying its files" (fun () ->
      with_repository
        [ ("lib/a.ml", "let a = 1\n"); ("vendor/inner.ml", "let b = 2\n") ]
        (fun () ->
          (* A gitlink entry stands for a checked-out submodule. *)
          let link =
            Exec.run
              [
                "git";
                "update-index";
                "--add";
                "--cacheinfo";
                "160000,0123456789abcdef0123456789abcdef01234567,vendor";
              ]
          in
          require (link.status = Exec.Exited 0) link.stderr;
          Mirror.synchronize ~root:"copy";
          assert_eq ~expected:Unix.S_LNK (Unix.lstat "copy/vendor").st_kind;
          assert_eq ~show:Fun.id
            ~expected:(Filename.concat (Sys.getcwd ()) "vendor")
            (Unix.readlink "copy/vendor");
          (* A second run keeps the link that is already there. *)
          Mirror.synchronize ~root:"copy";
          assert_eq ~show:Fun.id ~expected:"let b = 2\n"
            (read "copy/vendor/inner.ml")));
  it "should fail when Git does not answer" (fun () ->
      Exec.with_directory (fun root ->
          let cwd = Sys.getcwd () in
          Unix.chdir root;
          Fun.protect
            ~finally:(fun () -> Unix.chdir cwd)
            (fun () ->
              write ".git" "not a repository\n";
              raises ~expected:"Mirror.Failed"
                ~matches:(function
                  | Mirror.Failed message ->
                      String.starts_with ~prefix:"git ls-files" message
                  | _ -> false)
                (fun () -> Mirror.synchronize ~root:"copy"))));
  it "should skip a region that does not compile and build again" (fun () ->
      with_repository
        [
          ("dune-project", "(lang dune 3.0)\n");
          ("dune-workspace", "(lang dune 3.0)\n");
          ("dune", "(library (name subject))\n");
          ("subject.ml", "let value = 1\nlet other = 2\n");
        ]
        (fun () ->
          Mirror.synchronize ~root:"copy";
          let renders = ref 0 in
          let render ~skip =
            incr renders;
            let first, regions =
              if skip "subject.ml" 7 then ("let value = 1\n", [])
              else ("let value = (1 + \"x\")\n", [ (7, 12, 21) ])
            in
            let start = String.length first + 12 in
            [
              file ~path:"subject.ml"
                (first ^ "let other = (2)\n")
                (regions @ [ (8, start, start + 3) ]);
            ]
          in
          let skipped = Mirror.build ~root:"copy" [ "@all" ] render in
          assert_eq
            ~show:(fun regions ->
              String.concat " "
                (List.map
                   (fun (path, id) -> Printf.sprintf "%s#%d" path id)
                   regions))
            ~expected:[ ("subject.ml", 7) ]
            skipped;
          assert_eq ~show:Fun.id ~expected:"let value = 1\nlet other = (2)\n"
            (read "copy/subject.ml");
          assert_eq ~expected:2 !renders));
  it "should fail when the build breaks outside every region" (fun () ->
      with_repository
        [
          ("dune-project", "(lang dune 3.0)\n");
          ("dune-workspace", "(lang dune 3.0)\n");
          ("dune", "(library (name subject))\n");
          ("subject.ml", "let value = 1\n");
        ]
        (fun () ->
          Mirror.synchronize ~root:"copy";
          let broken ~skip:_ =
            [
              file ~path:"subject.ml" "let value = 1 + \"x\"\nlet other = (2)\n"
                [ (1, 32, 35) ];
            ]
          in
          raises ~expected:"Mirror.Failed"
            ~matches:(function
              | Mirror.Failed message ->
                  Test.contains message "the mirror does not build"
              | _ -> false)
            (fun () -> ignore (Mirror.build ~root:"copy" [ "@all" ] broken))))
