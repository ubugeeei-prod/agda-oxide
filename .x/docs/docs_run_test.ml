let describe, require, contains = Test.(describe, require, contains)

let node_available =
  match Exec.run ~timeout:30. [ "node"; "--version" ] with
  | { status = Exec.Exited 0; _ } -> true
  | _ -> false
  | exception _ -> false

let write path text =
  Exec.make_directories (Filename.dirname path);
  Exec.write_file path text

let () =
  describe "docs" @@ fun it ->
  match Array.to_list Sys.argv with
  | [ _; docs; ag2o; library; website ] ->
      let docs = Exec.absolute docs in
      let run arguments = Exec.run ~timeout:600. (docs :: arguments) in
      it "should reject a wrong number of arguments" (fun () ->
          let result = run [ "only-one" ] in
          require (result.status = Exec.Exited 2) "usage was not reported";
          require (contains result.stderr "Usage: docs_run") result.stderr);
      it
        "should write the built files and compare every page with its reference"
        (fun () ->
          if not node_available then
            print_endline "node is not available; skipping the run"
          else
            Exec.with_directory (fun directory ->
                let content = Filename.concat directory "content" in
                let reference = Filename.concat directory "reference" in
                let output = Filename.concat directory "output" in
                write
                  (Filename.concat content "index.md")
                  "# Home\n\nSee [the guide](guide/intro.md).\n";
                write (Filename.concat content "guide/intro.md") "# Intro\n";
                write
                  (Filename.concat reference "index.html")
                  "<html><body><h1>Home</h1><p>See <a \
                   href=\"guide/intro.html\">the guide</a>.</p></body></html>";
                let result =
                  run [ ag2o; library; content; reference; output ]
                in
                require (result.status = Exec.Exited 0) result.stderr;
                List.iter
                  (fun path ->
                    require
                      (Sys.file_exists (Filename.concat output path))
                      ("missing " ^ path))
                  [
                    "index.html";
                    "guide/intro.html";
                    "agda.css";
                    "search.json";
                    "comparison.txt";
                  ];
                require
                  (contains result.stdout "0 / 2 pages equal")
                  result.stdout;
                require
                  (contains result.stdout "guide/intro.html: no reference page")
                  result.stdout;
                (* The built page links to the generated page; the theme adds
                   the chrome that the reference lacks. *)
                require
                  (contains result.stdout "index.html: differs")
                  result.stdout));
      it "should record how the Agda-built documentation compares with the site"
        (fun () ->
          if not node_available then
            print_endline "node is not available; skipping the run"
          else
            Exec.with_directory (fun output ->
                let result =
                  run
                    [
                      ag2o;
                      library;
                      Filename.concat website "content";
                      website;
                      output;
                    ]
                in
                require (result.status = Exec.Exited 0) result.stderr;
                Snap.check ~file:".snap/comparison.snap"
                  ~path:".x/docs/.snap/comparison.snap" result.stdout))
  | _ ->
      Test.fail "docs_run_test expects docs_run, ag2o, lib/agda and apps/docs"
