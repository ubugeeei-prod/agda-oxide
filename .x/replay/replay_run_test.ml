let describe, require, contains = Test.(describe, require, contains)
let replay = ref ""

(* A dump may be written by a helper linked into the test executable.
   Read the owner from the same explicit module lists that Dune builds. *)
let test_owners ~entry text =
  let field key fields =
    List.find_map
      (function
        | Sexp.Group (Sexp.Atom name :: values) when name = key -> Some values
        | _ -> None)
      fields
  in
  let owners = Hashtbl.create 128 in
  let add names modules =
    List.iter
      (function
        | Sexp.Atom stem ->
            let file = String.uncapitalize_ascii stem ^ ".ml" in
            if Hashtbl.mem owners file then
              Test.failf "multiple test stanzas own %s" file;
            Hashtbl.add owners file names
        | _ -> Test.fail "expected explicit test modules")
      modules
  in
  Sexp.parse_many text
  |> List.iter (function
       | Sexp.Group (Sexp.Atom "test" :: fields) -> (
           match (field "name" fields, field "modules" fields) with
           | Some [ Sexp.Atom name ], Some modules -> add [ name ] modules
           | _ -> Test.fail "expected a named test with explicit modules")
       | Sexp.Group (Sexp.Atom "tests" :: fields) -> (
           match (field "names" fields, field "modules" fields) with
           | Some names, Some modules ->
               let name = function
                 | Sexp.Atom stem -> stem
                 | _ -> Test.fail "expected explicit test names"
               in
               add (List.map name names) modules
           | _ -> Test.fail "expected named tests with explicit modules")
       | _ -> ());
  fun file ->
    match Hashtbl.find_opt owners file with
    | Some [ name ] -> name ^ ".exe"
    | Some names -> (
        (* In a grouped stanza a helper is shared. Find the one entry
           point that actually invokes the generator. *)
        let stem = Filename.remove_extension file in
        let call = String.capitalize_ascii stem ^ ".run" in
        let invokes name = name = stem || contains (entry name) call in
        match List.filter invokes names with
        | [ name ] -> name ^ ".exe"
        | _ -> Test.failf "expected one test entry point for %s" file)
    | None -> Test.failf "no test executable owns dump in %s" file

(* This executable also stands in for a generator and for Agda. As the
   generator FAKE, it writes cases whose text tells the stand-in Agda what to
   do, and prints agx's verdict on each. Seed 13 fails, and seed 14 prints
   one verdict too few. *)
let fake_cases =
  [|
    ("accept", "A");
    ("reject", "R");
    ("reject", "A\tagx found no problem");
    ("accept", "R\tagx refused it");
    ("crash", "P");
    ("hang", "A");
  |]

let fake_generator directory =
  let seed = int_of_string (Sys.getenv "AGX_FAKE_SEED") in
  let count = int_of_string (Sys.getenv "AGX_FAKE_COUNT") in
  if seed = 13 then exit 1;
  for index = 0 to count - 1 - if seed = 14 then 1 else 0 do
    let text, verdict = fake_cases.(index mod Array.length fake_cases) in
    let name = Printf.sprintf "C%d" index in
    Out_channel.with_open_bin
      (Filename.concat directory (name ^ ".agda"))
      (fun channel -> output_string channel text);
    Printf.printf "%s %s\n" name verdict
  done;
  print_endline "fake: 1 named cases passed";
  exit 0

let fake_agda arguments =
  match arguments with
  | [ "--numeric-version" ] ->
      print_endline
        (Option.value ~default:"2.8.0" (Sys.getenv_opt "AGX_FAKE_VERSION"));
      exit 0
  | _ -> (
      let file = List.nth arguments (List.length arguments - 1) in
      match In_channel.with_open_bin file In_channel.input_all with
      | "accept" -> exit 0
      | "reject" -> exit 42
      | "crash" -> exit 3
      | _ ->
          Unix.sleep 60;
          exit 0)

let () =
  (match (Sys.getenv_opt "AGX_FAKE_DUMP", List.tl (Array.to_list Sys.argv)) with
  | Some directory, _ -> fake_generator directory
  | None, ("--numeric-version" | "--no-libraries") :: _ ->
      fake_agda (List.tl (Array.to_list Sys.argv))
  | None, _ -> ());
  replay := Exec.absolute Sys.argv.(1);
  describe "replay command" @@ fun it ->
  let self = Exec.absolute Sys.executable_name in
  let run ?(environment = []) code arguments =
    let result =
      Exec.run
        ~environment:(Exec.environment_with environment)
        ~timeout:120. (!replay :: arguments)
    in
    require
      (result.status = Exec.Exited code)
      (Printf.sprintf "expected exit %d for [%s]: %s%s" code
         (String.concat " " arguments)
         result.stdout result.stderr);
    result
  in
  let fake out =
    [ "--generator"; "fake=" ^ self ^ ":FAKE"; "--agda"; self; "--out"; out ]
  in
  it "should print help" (fun () ->
      require
        (contains (run 0 [ "--help" ]).stdout "--seed N")
        "the usage names the seed");
  it "should treat invalid invocations as usage errors" (fun () ->
      List.iter
        (fun arguments -> ignore (run 2 arguments))
        [
          [ "--unknown" ];
          [ "--seed"; "x" ];
          [ "--count"; "0" ];
          [ "--jobs"; "-1" ];
          [ "--timeout"; "never" ];
          [ "--generator"; "fake" ];
          [ "--generator"; "fake=:FAKE" ];
          [ "--generator"; "fake=path:" ];
          [ "--generator"; "=path:FAKE" ];
          [ "--seed" ];
        ]);
  it "should map a generator helper to its executable regardless of its name"
    (fun () ->
      let owner =
        test_owners
          ~entry:(fun _ -> assert false)
          "(test (modules shared_cases suite) (name suite))"
      in
      Test.assert_eq ~expected:"suite.exe" (owner "shared_cases.ml"));
  it "should resolve a shared generator through the entry that runs it"
    (fun () ->
      let entry = function
        | "suite" -> "let () = Shared_cases.run ()"
        | _ -> "let () = Other.run ()"
      in
      let owner =
        test_owners ~entry
          "(tests (names first suite) (modules first shared_cases suite))"
      in
      Test.assert_eq ~expected:"suite.exe" (owner "shared_cases.ml"));
  it "should list a generator for every dump in the elaboration tests"
    (fun () ->
      let listed =
        String.split_on_char '\n' (run 0 [ "--list" ]).stdout
        |> List.filter_map (fun line ->
               match String.split_on_char ' ' line with
               | [ _; executable; prefix ] ->
                   Some (Filename.basename executable, prefix)
               | _ -> None)
      in
      let rules, files =
        Array.sub Sys.argv 2 (Array.length Sys.argv - 2)
        |> Array.to_list
        |> List.partition (String.ends_with ~suffix:".dune")
      in
      let read file = In_channel.with_open_bin file In_channel.input_all in
      let entry name =
        files
        |> List.find (fun path -> Filename.basename path = name ^ ".ml")
        |> read
      in
      let owner =
        List.map read rules |> String.concat "\n" |> test_owners ~entry
      in
      let dumped =
        files
        |> List.concat_map (fun file ->
               let text = read file in
               (* Each generator reads its directory with
                  [Sys.getenv_opt "AGX_<PREFIX>_DUMP"]. *)
               let marker = "getenv_opt \"AGX_" in
               let rec find from found =
                 if from + String.length marker > String.length text then found
                 else if String.sub text from (String.length marker) <> marker
                 then find (from + 1) found
                 else
                   let start = from + String.length marker in
                   let close = String.index_from text start '"' in
                   let name = String.sub text start (close - start) in
                   if String.ends_with ~suffix:"_DUMP" name then
                     find close
                       (( owner (Filename.basename file),
                          String.sub name 0 (String.length name - 5) )
                       :: found)
                   else find close found
               in
               find 0 [])
      in
      Test.assert_eq ~expected:(List.sort compare dumped)
        (List.sort compare listed));
  it "should read accepted rewrite cases that produce warnings" (fun () ->
      Exec.with_directory (fun out ->
          let rewriting =
            Exec.absolute "../../agda-oxide/semantics/elab/rewriting_test.exe"
          in
          let result =
            Exec.in_directory (Filename.dirname rewriting) (fun () ->
                Exec.run
                  ~environment:
                    (Exec.environment_with
                       [
                         ("AGX_REWRITING_DUMP", Some out);
                         ("AGX_REWRITING_SEED", Some "492107");
                         ("AGX_REWRITING_COUNT", Some "3");
                       ])
                  ~timeout:30. [ rewriting ])
          in
          Test.assert_eq ~expected:(Exec.Exited 0) result.status;
          require
            (contains result.stdout "R2 A\n")
            "the accepted case has a replay verdict";
          require
            (contains result.stdout "R1 R\t")
            "the rejected case includes its diagnostic"));
  it "should list wrong acceptances, refusals, and undecided cases" (fun () ->
      Exec.with_directory (fun out ->
          let result =
            run 1 (fake out @ [ "--count"; "6"; "--timeout"; "1" ])
          in
          List.iter
            (fun line ->
              require (contains result.stdout line) ("missing: " ^ line))
            [
              "fake seed 2: 6 cases, 2 agree, 1 wrong acceptances, 1 refusals, \
               2 undecided";
              "  wrong acceptance: " ^ out
              ^ "/fake_2/C2.agda (agx accepts, Agda rejects): agx found no \
                 problem";
              "  refusal: " ^ out
              ^ "/fake_2/C3.agda (agx rejects, Agda accepts): agx refused it";
              "C4.agda (agx rejects, Agda exited with 3): P";
              "C5.agda (agx accepts, Agda timed out)";
            ];
          Test.equal_string ~expected:result.stdout
            (In_channel.with_open_bin
               (Filename.concat out "report.txt")
               In_channel.input_all);
          require
            (Sys.file_exists (Filename.concat out "fake_2/C0.log"))
            "Agda's output for a case is kept beside it"));
  it "should succeed when agx accepts nothing that Agda rejects" (fun () ->
      Exec.with_directory (fun out ->
          let result =
            run 0
              (fake out
              @ [ "--count"; "2"; "--seed"; "5"; "--seed"; "6"; "--jobs"; "1" ]
              @ [ "fake" ])
          in
          require
            (contains result.stdout "fake seed 5: 2 cases, 2 agree"
            && contains result.stdout "fake seed 6: 2 cases, 2 agree")
            "each seed is replayed";
          (* A rerun replaces the earlier cases. *)
          ignore (run 0 (fake out @ [ "--count"; "1"; "--seed"; "5" ]));
          require
            (not (Sys.file_exists (Filename.concat out "fake_5/C1.agda")))
            "the earlier cases are removed"));
  it "should fail when a generator fails or miscounts its cases" (fun () ->
      Exec.with_directory (fun out ->
          require
            (contains
               (run 1 (fake out @ [ "--count"; "2"; "--seed"; "13" ])).stdout
               "fake seed 13: the generator failed")
            "a failing generator is reported";
          require
            (contains
               (run 2 (fake out @ [ "--count"; "2"; "--seed"; "14" ])).stderr
               "fake printed 1 verdicts for 2 cases")
            "a miscount is reported"));
  it "should refuse unknown generators and other Agda releases" (fun () ->
      Exec.with_directory (fun out ->
          require
            (contains (run 2 (fake out @ [ "missing" ])).stderr
               "unknown generator: missing")
            "an unknown name is reported";
          require
            (contains
               (run 2
                  [
                    "--generator";
                    "ghost=/nonexistent/agx_replay_ghost:GHOST";
                    "--agda";
                    self;
                    "--out";
                    out;
                  ])
                 .stderr
               "missing generator executable")
            "a missing executable is reported";
          require
            (contains
               (run
                  ~environment:[ ("AGX_FAKE_VERSION", Some "2.6.4") ]
                  2 (fake out))
                 .stderr "needs pinned Agda 2.8.0")
            "another release is refused";
          require
            (contains
               (run 2
                  [ "--agda"; "/nonexistent/agx_replay_agda"; "--out"; out ])
                 .stderr "cannot run")
            "a missing Agda is reported"))
