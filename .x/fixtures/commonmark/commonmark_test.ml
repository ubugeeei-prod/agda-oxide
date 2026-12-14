(* Render every example of the CommonMark specification and of the GFM
   extension sections with ag2o-markdown, compiled to JavaScript and run by
   Node, and compare the HTML byte for byte. The report of passing counts and
   failing examples is a snapshot, so a change in either direction shows. *)

let describe, require = Test.(describe, require)

type example = {
  suite : string;
  number : int;
  section : string;
  markdown : string;
  html : string;
}

let fence = String.make 32 '`'

(* The spec writes a tab as a right arrow. *)
let tabs text =
  let arrow = "\xe2\x86\x92" in
  let buffer = Buffer.create (String.length text) in
  let length = String.length text in
  let rec go index =
    if index >= length then ()
    else if index + 3 <= length && String.sub text index 3 = arrow then (
      Buffer.add_char buffer '\t';
      go (index + 3))
    else (
      Buffer.add_char buffer text.[index];
      go (index + 1))
  in
  go 0;
  Buffer.contents buffer

let examples ~suite text =
  let lines = String.split_on_char '\n' text in
  let joined lines =
    String.concat "" (List.rev_map (fun l -> l ^ "\n") lines)
  in
  let rec outside section number found = function
    | [] -> List.rev found
    | line :: rest when String.starts_with ~prefix:(fence ^ " example") line ->
        inside_markdown section number found [] rest
    | line :: rest when String.starts_with ~prefix:"#" line ->
        let title =
          String.trim
            (String.sub line
               (String.index line ' ' + 1)
               (String.length line - String.index line ' ' - 1))
        in
        outside title number found rest
    | _ :: rest -> outside section number found rest
  and inside_markdown section number found markdown = function
    | "." :: rest -> inside_html section number found markdown [] rest
    | line :: rest ->
        inside_markdown section number found (line :: markdown) rest
    | [] -> failwith "unterminated example"
  and inside_html section number found markdown html = function
    | line :: rest when line = fence ->
        let example =
          {
            suite;
            number = number + 1;
            section;
            markdown = tabs (joined markdown);
            html = tabs (joined html);
          }
        in
        outside section (number + 1) (example :: found) rest
    | line :: rest ->
        inside_html section number found markdown (line :: html) rest
    | [] -> failwith "unterminated example"
  in
  outside "" 0 [] lines

let driver =
  {|import { readFileSync, writeFileSync } from "node:fs";
const [, , module, name, input, output] = process.argv;
const exports = await import(module);
writeFileSync(output, exports[name](readFileSync(input, "utf8")));
|}

let node_available =
  match Exec.run ~timeout:30. [ "node"; "--version" ] with
  | { status = Exec.Exited 0; _ } -> true
  | _ -> false
  | exception _ -> false

(* The HTML of each example, rendered by the export that a suite names:
   CommonMark alone, or with the GFM extensions. *)
let render ~ag2o ~library examples =
  Exec.with_directory (fun directory ->
      let compiled = Filename.concat directory "markdown.mjs" in
      let build =
        Exec.run ~timeout:600.
          [
            ag2o;
            "build";
            "--target";
            "js";
            "--include";
            Filename.concat library "prelude";
            "--export";
            "render-all";
            "--export";
            "render-all-commonmark";
            "-o";
            compiled;
            Filename.concat library "markdown/markdown/batch.agda";
          ]
      in
      if build.status <> Exec.Exited 0 then
        Test.fail ("ag2o build failed: " ^ build.stderr);
      let script = Filename.concat directory "driver.mjs" in
      Exec.write_file script driver;
      let suite name examples =
        let input = Filename.concat directory "input.txt" in
        let output = Filename.concat directory "output.txt" in
        Exec.write_file input
          (String.concat "\000" (List.map (fun e -> e.markdown) examples));
        let run =
          Exec.run ~timeout:600.
            [
              "node"; "--stack-size=8000"; script; compiled; name; input; output;
            ]
        in
        if run.status <> Exec.Exited 0 then
          Test.fail ("node failed: " ^ run.stderr);
        String.split_on_char '\000' (Exec.read_file output)
      in
      let commonmark, gfm =
        List.partition (fun e -> e.suite = "commonmark-0.31.2") examples
      in
      suite "render_all_commonmark" commonmark @ suite "render_all" gfm)

let report examples outputs =
  let buffer = Buffer.create 65536 in
  let suites = List.sort_uniq compare (List.map (fun e -> e.suite) examples) in
  let results = List.combine examples outputs in
  List.iter
    (fun suite ->
      let own = List.filter (fun (e, _) -> e.suite = suite) results in
      let passed = List.filter (fun (e, html) -> e.html = html) own in
      Printf.bprintf buffer "%s: %d / %d passed\n" suite (List.length passed)
        (List.length own))
    suites;
  (* Per section, then each failing example. *)
  let sections =
    List.fold_left
      (fun acc (e, html) ->
        let key = (e.suite, e.section) in
        let passed, total =
          Option.value ~default:(0, 0) (List.assoc_opt key acc)
        in
        (key, (passed + Bool.to_int (e.html = html), total + 1))
        :: List.remove_assoc key acc)
      [] results
    |> List.rev
  in
  Buffer.add_string buffer "\n";
  List.iter
    (fun ((suite, section), (passed, total)) ->
      Printf.bprintf buffer "%s · %s: %d / %d\n" suite section passed total)
    sections;
  Buffer.add_string buffer "\nFailing examples\n";
  List.iter
    (fun (e, html) ->
      if e.html <> html then
        Printf.bprintf buffer "%s %d %s\n" e.suite e.number e.section)
    results;
  Buffer.contents buffer

let () =
  describe "commonmark conformance" @@ fun it ->
  match Array.to_list Sys.argv with
  | [ _; ag2o; library ] ->
      it "should parse every example of both specifications" (fun () ->
          let spec =
            examples ~suite:"commonmark-0.31.2" (Exec.read_file "spec.txt")
          in
          let gfm =
            examples ~suite:"gfm-0.29"
              (Exec.read_file "gfm-extensions-spec.txt")
          in
          Test.equal_int ~expected:652 (List.length spec);
          Test.equal_int ~expected:24 (List.length gfm));
      it "should render the examples as the snapshot records" (fun () ->
          if not node_available then
            print_endline "node is not available; skipping the run"
          else
            let all =
              examples ~suite:"commonmark-0.31.2" (Exec.read_file "spec.txt")
              @ examples ~suite:"gfm-0.29"
                  (Exec.read_file "gfm-extensions-spec.txt")
            in
            let outputs = render ~ag2o ~library all in
            require
              (List.length outputs = List.length all)
              "one output per example";
            Snap.check ~file:".snap/conformance.snap"
              ~path:".x/fixtures/commonmark/.snap/conformance.snap"
              (report all outputs))
  | _ -> Test.fail "commonmark_test expects ag2o and the lib/agda directory"
