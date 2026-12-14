(* Coverage: build the implementations below the given directories with every
   region counted, run the tests, and report the lines and outcomes that no
   test reached. The build happens in a mirror of the repository, so the
   working tree and its build directory are never changed. *)

let usage =
  "Usage: cover [--missed] [--tests DIRECTORY]... [DIRECTORY...]\n\
   Measures the implementations below each DIRECTORY, by default lib and\n\
   agda-oxide, while the tests run: every test of the workspace, or those\n\
   below each --tests DIRECTORY. --missed lists the lines and outcomes that\n\
   no test reached; .tools/coverage/report.txt always has them."

let mirror = "_build_cover/oxide"
let results = ".tools/coverage"
let fail message = raise (Mirror.Failed message)

let read_file, write_file, make_directories =
  Exec.(read_file, write_file, make_directories)

let under directory path =
  String.equal directory "."
  || String.equal directory path
  || String.starts_with ~prefix:(directory ^ "/") path

(* Tests and the fixtures they read are not what the tests measure. *)
let implementation path =
  Filename.check_suffix path ".ml"
  && (not (Filename.check_suffix path "_test.ml"))
  && not (under ".x/fixtures" path)

type target = {
  path : string;
  source : string;
  plan : Cover.plan;
  mutable instrumented : Cover.instrumented;
}

let targets directories =
  Mirror.sources ()
  |> List.filter (fun path ->
         implementation path
         && List.exists (fun directory -> under directory path) directories)
  |> List.sort String.compare
  |> List.map (fun path ->
         let source = read_file path in
         let plan =
           try Cover.plan source
           with Cover.Syntax_error message -> fail (path ^ ": " ^ message)
         in
         { path; source; plan; instrumented = { text = source; regions = [] } })

let build targets =
  let render ~skip =
    List.map
      (fun target ->
        target.instrumented <-
          (try
             Cover.instrument ~key:target.path ~skip:(skip target.path)
               target.source target.plan
           with Invalid_argument message -> fail (target.path ^ ": " ^ message));
        {
          Mirror.path = target.path;
          text = target.instrumented.text;
          regions =
            List.map
              (fun (id, (span : Cover.span)) ->
                { Mirror.id; start = span.start; stop = span.stop })
              target.instrumented.regions;
        })
      targets
  in
  Mirror.build ~root:mirror [ "@all" ] render

let environment record = Exec.environment_with [ (Cover.variable, Some record) ]

(* Tests that passed before are run again: a run records only what it reaches. *)
let run_tests ~record aliases =
  let result =
    Exec.run ~environment:(environment record) ~timeout:3600.
      ~max_output:(64 * 1024 * 1024)
      ([ "dune"; "build"; "--root"; mirror; "--profile"; "release"; "--force" ]
      @ aliases)
  in
  if result.status <> Exited 0 then
    fail
      ("the tests do not pass with every region counted:\n" ^ result.stdout
     ^ result.stderr)

(* Every process that ran appended its own records. A record of another
   program, or one cut short, has another length and is left out. *)
let hits ~record targets =
  let joined = Hashtbl.create 256 in
  List.iter
    (fun target ->
      Hashtbl.replace joined target.path
        (String.make (List.length target.plan.points) '0'))
    targets;
  let ignored = ref 0 in
  if Sys.file_exists record then
    In_channel.with_open_bin record (fun channel ->
        let rec go () =
          match In_channel.input_line channel with
          | None -> ()
          | Some line ->
              (match Cover.record line with
              | Some (key, hits) -> (
                  match
                    Option.bind (Hashtbl.find_opt joined key) (Cover.union hits)
                  with
                  | Some union -> Hashtbl.replace joined key union
                  | None -> incr ignored)
              | None -> incr ignored);
              go ()
        in
        go ());
  (joined, !ignored)

let percent hit total =
  if total = 0 then "     -"
  else Printf.sprintf "%5.1f%%" (100. *. float_of_int hit /. float_of_int total)

let row name (report : Cover.report) =
  Printf.sprintf "%-52s lines %5d/%-5d %s   outcomes %5d/%-5d %s" name
    report.lines_hit report.lines
    (percent report.lines_hit report.lines)
    report.outcomes_hit report.outcomes
    (percent report.outcomes_hit report.outcomes)

let missed (report : Cover.report) =
  let lines =
    Cover.ranges report.missed_lines
    |> List.map (fun (first, last) ->
           if first = last then string_of_int first
           else Printf.sprintf "%d-%d" first last)
  in
  (if lines = [] then [] else [ "  lines " ^ String.concat ", " lines ])
  @ List.map
      (fun (point : Cover.point) ->
        Printf.sprintf "  %d:%d %s" point.line point.column
          (Option.value point.outcome ~default:""))
      report.missed_outcomes

let total reports =
  List.fold_left
    (fun (sum : Cover.report) (_, (report : Cover.report)) ->
      {
        sum with
        lines = sum.lines + report.lines;
        lines_hit = sum.lines_hit + report.lines_hit;
        outcomes = sum.outcomes + report.outcomes;
        outcomes_hit = sum.outcomes_hit + report.outcomes_hit;
      })
    {
      lines = 0;
      lines_hit = 0;
      outcomes = 0;
      outcomes_hit = 0;
      missed_lines = [];
      missed_outcomes = [];
    }
    reports

let json reports ~skipped =
  let counts (report : Cover.report) =
    [
      ("lines", Json.int report.lines);
      ("lines_hit", Json.int report.lines_hit);
      ("outcomes", Json.int report.outcomes);
      ("outcomes_hit", Json.int report.outcomes_hit);
    ]
  in
  Json.object_
    ((("schema", Json.int 1) :: counts (total reports))
    @ [
        ("skipped_points", Json.int skipped);
        ( "files",
          Json.array
            (List.map
               (fun (path, report) ->
                 Json.object_ (("path", Json.string path) :: counts report))
               reports) );
      ])

let without_trailing_slash directory =
  if String.ends_with ~suffix:"/" directory && String.length directory > 1 then
    String.sub directory 0 (String.length directory - 1)
  else directory

(* The Dune aliases that run the tests below each directory, or every test. *)
let test_aliases tests =
  match List.map without_trailing_slash tests with
  | [] -> [ "@runtest" ]
  | tests ->
      List.map
        (fun directory ->
          if String.equal directory "." then "@runtest"
          else "@" ^ directory ^ "/runtest")
        tests

(* Whether to list what was missed, the test directories, and the measured
   directories, in the order given. *)
let rec options listed tests directories = function
  | ("--help" | "-help" | "help") :: _ ->
      print_endline usage;
      exit 0
  | "--missed" :: rest -> options true tests directories rest
  | "--tests" :: directory :: rest ->
      options listed (directory :: tests) directories rest
  | argument :: _ when String.starts_with ~prefix:"-" argument ->
      prerr_endline usage;
      exit 2
  | directory :: rest -> options listed tests (directory :: directories) rest
  | [] -> (listed, List.rev tests, List.rev directories)

(* Report a file per row, its misses below it with [listed], and the total.
   The files under [results] always have the misses. *)
let publish ~listed ~skipped targets reports =
  let table = List.map (fun (path, report) -> row path report) reports in
  let summary = row "total" (total reports) in
  let details =
    List.concat_map
      (fun (path, report) -> row path report :: missed report)
      reports
  in
  write_file
    (Filename.concat results "report.txt")
    (String.concat "\n" (details @ [ summary; "" ]));
  write_file
    (Filename.concat results "coverage.json")
    (Json.render (json reports ~skipped:(List.length skipped)) ^ "\n");
  List.iter print_endline (if listed then details else table);
  print_endline summary;
  List.iter
    (fun (path, id) ->
      let target = List.find (fun target -> target.path = path) targets in
      let point = List.nth target.plan.points id in
      Printf.printf
        "%s:%d:%d did not compile with a counter and is not counted\n" path
        point.line point.column)
    skipped

let main () =
  let listed, tests, directories =
    options false [] [] (List.tl (Array.to_list Sys.argv))
  in
  let directories =
    if directories = [] then [ "lib"; "agda-oxide" ] else directories
  in
  List.iter
    (fun directory ->
      if not (Sys.file_exists directory && Sys.is_directory directory) then (
        prerr_endline ("cover: not a directory: " ^ directory);
        exit 2))
    (directories @ tests);
  let directories = List.map without_trailing_slash directories in
  let aliases = test_aliases tests in
  Mirror.synchronize ~root:mirror;
  let targets = targets directories in
  if targets = [] then
    fail ("no implementations below " ^ String.concat " " directories);
  Printf.eprintf "cover: building %d implementations\n%!" (List.length targets);
  let skipped = build targets in
  let record =
    Filename.concat (Sys.getcwd ()) (Filename.concat results "hits")
  in
  make_directories results;
  if Sys.file_exists record then Sys.remove record;
  Printf.eprintf "cover: running %s\n%!" (String.concat " " aliases);
  run_tests ~record aliases;
  let joined, ignored = hits ~record targets in
  let reports =
    List.map
      (fun target ->
        let hits = Hashtbl.find joined target.path in
        ( target.path,
          Cover.report target.plan target.instrumented ~hit:(fun id ->
              hits.[id] = '1') ))
      targets
  in
  publish ~listed ~skipped targets reports;
  if ignored > 0 then
    Printf.printf "%d records of other programs were left out\n" ignored

let () =
  try main ()
  with Mirror.Failed message ->
    prerr_endline ("cover: " ^ message);
    exit 1
