let describe, equal_string, raises, require, assert_eq =
  Test.(describe, equal_string, raises, require, assert_eq)

let contains = Test.contains

let repository action =
  Exec.with_directory (fun root ->
      let root = Unix.realpath root in
      Exec.in_directory root (fun () -> action root))

let stage ?(store = ".tools/snap") root path bytes =
  let key = "AGX_SNAP_DIR" in
  let previous = Option.value ~default:"" (Sys.getenv_opt key) in
  (* The suite stages snapshots on its only domain. *)
  let set value = (Unix.putenv [@alert "-unsafe_multidomain"]) key value in
  set (Filename.concat root store);
  Fun.protect
    ~finally:(fun () -> set previous)
    (fun () ->
      let staged = "proposal staged, review it before accepting" in
      raises ~expected:staged
        ~matches:(function
          | Failure message -> String.ends_with ~suffix:staged message
          | _ -> false)
        (fun () -> Snap.check ~file:(Filename.concat root path) ~path bytes))

let write path bytes =
  Out_channel.with_open_bin path (fun channel -> output_string channel bytes)

let read path = In_channel.with_open_bin path In_channel.input_all

let () =
  let executable = Exec.absolute Sys.argv.(1) in
  (* The runner reads AGX_SNAP_DIR, which [./x snap test] sets for this suite
     too. Run it with the default store unless a case names another. *)
  let run ?(status = 0) ?store arguments =
    let environment = Exec.environment_with [ ("AGX_SNAP_DIR", store) ] in
    let result = Exec.run ~environment (executable :: arguments) in
    assert_eq ~expected:(Exec.Exited status) result.status;
    result
  in
  describe "snap" @@ fun it ->
  it "should report help, usage, empty lists, and missing proposals" (fun () ->
      repository (fun _ ->
          let help = run [ "--help" ] in
          require
            (String.starts_with ~prefix:"Usage: x snap" help.stdout)
            "help should describe the command";
          let usage = run ~status:2 [ "accept"; "a.snap"; "b.snap" ] in
          equal_string ~expected:help.stdout usage.stderr;
          let missing = run ~status:1 [ "review"; "missing.snap" ] in
          require
            (String.starts_with ~prefix:"snap: " missing.stderr)
            "missing proposals should report a failure";
          let empty = run [ "list" ] in
          equal_string ~expected:"No pending snapshots.\n" empty.stdout));
  it "should list pending paths in order and bound the default review"
    (fun () ->
      repository (fun root ->
          List.iter
            (fun path -> stage root path "body\n")
            [ "e.snap"; "b.snap"; "d.snap"; "a.snap"; "c.snap" ];
          let listed = run [ "list" ] in
          equal_string ~expected:"a.snap\nb.snap\nc.snap\nd.snap\ne.snap\n"
            listed.stdout;
          let reviewed = run [ "review" ] in
          require
            (contains reviewed.stdout "+++ d.snap\n")
            "default review should show four proposals";
          require
            (not (contains reviewed.stdout "+++ e.snap\n"))
            "default review should omit the fifth proposal";
          require
            (contains reviewed.stdout "[1 more proposal]")
            "the omitted proposal should be counted";
          let selected = run [ "review"; "e.snap" ] in
          require
            (contains selected.stdout "+++ e.snap\n")
            "the omitted proposal should remain accessible"));
  it "should render adjacent context and escape terminal control bytes"
    (fun () ->
      repository (fun root ->
          let path = "diagnostic.snap" in
          write path "hidden\nfirst\nsecond\nbefore\nthird\nfourth\nhidden\n";
          stage root path
            "hidden\n\
             first\n\
             second\n\
             after\t\027[31m\r\000\255\\\n\
             third\n\
             fourth\n\
             hidden\n";
          let result = run [ "review"; path ] in
          equal_string
            ~expected:
              ("--- diagnostic.snap\n+++ diagnostic.snap\n  first\n  second\n"
             ^ "- before\n\
                + after\\t\\x1b[31m\\r\\x00\\xff\\\\\n\
               \  third\n\
               \  fourth\n")
            result.stdout;
          equal_string
            ~expected:"hidden\nfirst\nsecond\nbefore\nthird\nfourth\nhidden\n"
            (read path)));
  it "should preserve visible Unicode and escape formatting controls" (fun () ->
      repository (fun root ->
          let path = "λ.snap" in
          let visible = "error · Set₁ ╭── ⟦⊤⟧ 😀" in
          let controls =
            "\u{009b}[31m\u{2028}\u{2029}\u{061c}\u{200d}\u{202e}\u{2067}\u{feff}\u{110bd}\u{e007f}\u{fe0f}\127\237\160\128\\"
          in
          let escaped =
            "\\u{9b}[31m\\u{2028}\\u{2029}\\u{61c}\\u{200d}\\u{202e}\\u{2067}\\u{feff}\\u{110bd}\\u{e007f}\\u{fe0f}\\x7f\\xed\\xa0\\x80\\\\"
          in
          stage root path (visible ^ controls ^ "\n");
          let result = run [ "review"; path ] in
          equal_string
            ~expected:
              ("--- λ.snap (new snapshot)\n+++ λ.snap\n+ " ^ visible ^ escaped
             ^ "\n")
            result.stdout));
  it "should clip source bytes at a complete UTF-8 scalar" (fun () ->
      repository (fun root ->
          let path = "clipped.snap" in
          let examples =
            List.concat_map
              (fun scalar ->
                let width = String.length scalar in
                let fits = String.make (160 - width) 'a' in
                let crosses = String.make (161 - width) 'b' in
                [
                  (fits ^ scalar ^ "!", fits ^ scalar);
                  (crosses ^ scalar ^ "!", crosses);
                ])
              [ "λ"; "⟦"; "😀" ]
            @ [ (String.make 159 'c' ^ "\255!", String.make 159 'c' ^ "\\xff") ]
          in
          let lines project = String.concat "" (List.map project examples) in
          stage root path (lines (fun (input, _) -> input ^ "\n"));
          let result = run [ "review"; path ] in
          equal_string
            ~expected:
              ("--- clipped.snap (new snapshot)\n+++ clipped.snap\n"
              ^ lines (fun (_, shown) ->
                    "+ " ^ shown ^ " ... [line truncated]\n"))
            result.stdout));
  it "should keep adjacent empty lines when a change only removes text"
    (fun () ->
      repository (fun root ->
          let path = "blank.snap" in
          write path "\nremove\n\n";
          stage root path "\n\n";
          let result = run [ "review"; path ] in
          equal_string
            ~expected:"--- blank.snap\n+++ blank.snap\n  \n- remove\n  \n"
            result.stdout));
  it "should bound changed lines and long byte ranges" (fun () ->
      repository (fun root ->
          let path = "large.snap" in
          let lines prefix =
            List.init 12 (fun line -> Printf.sprintf "%s%d\n" prefix line)
            |> String.concat ""
          in
          write path (lines "before-");
          stage root path (String.make 4096 'a' ^ "\n" ^ lines "after-");
          let result = run [ "review"; path ] in
          List.iter
            (fun marker ->
              require
                (contains result.stdout marker)
                ("missing output limit marker: " ^ marker))
            [ "[line truncated]"; "[more removed lines]"; "[more added lines]" ];
          require
            (String.length result.stdout < 1024)
            "a long line or change should not expand the review";
          require
            (not (contains result.stdout "after-10"))
            "omitted changed lines should stay outside the review"));
  it "should accept exact bytes for one path and reject another proposal"
    (fun () ->
      repository (fun root ->
          let path = "nested/.snap/new.snap" and other = "other.snap" in
          stage root path "raw\000";
          stage root other "different\n";
          let result = run [ "review"; path ] in
          require
            (contains result.stdout "No newline at end of file")
            "the review should mark a missing final newline";
          ignore (run [ "accept"; path ]);
          equal_string ~expected:"raw\000" (read path);
          let remaining = run [ "list" ] in
          equal_string ~expected:"other.snap\n" remaining.stdout;
          ignore (run [ "reject"; other ]);
          require
            (not (Sys.file_exists other))
            "rejecting a new snapshot should leave its destination absent";
          let empty = run [ "list" ] in
          equal_string ~expected:"No pending snapshots.\n" empty.stdout));
  it "should preserve a stale snapshot and its pending proposal" (fun () ->
      repository (fun root ->
          let path = "changed.snap" in
          write path "original\n";
          stage root path "proposal\n";
          write path "external write\n";
          ignore (run ~status:1 [ "accept"; path ]);
          equal_string ~expected:"external write\n" (read path);
          let pending = run [ "list" ] in
          equal_string ~expected:"changed.snap\n" pending.stdout;
          ignore (run [ "reject"; path ]);
          equal_string ~expected:"external write\n" (read path)));
  it "should read and settle the proposals in the store AGX_SNAP_DIR names"
    (fun () ->
      repository (fun root ->
          stage ~store:"custom" root "a.snap" "body\n";
          equal_string ~expected:"No pending snapshots.\n"
            (run [ "list" ]).stdout;
          equal_string ~expected:"a.snap\n"
            (run ~store:"custom" [ "list" ]).stdout;
          equal_string ~expected:"a.snap\n"
            (run ~store:(Filename.concat root "custom") [ "list" ]).stdout;
          ignore (run ~store:"custom" [ "accept"; "a.snap" ]);
          equal_string ~expected:"body\n" (read "a.snap");
          equal_string ~expected:"No pending snapshots.\n"
            (run ~store:"custom" [ "list" ]).stdout))
