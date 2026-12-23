(* Fill every goal of the given Agda files with [Fill.run] and, given a
   pinned Agda, with Agda's own auto, and print one table row per goal.

   synthesis [--agda AGDA] [--include DIR]... FILE...

   Agda writes interface files beside its inputs, so give it copies. Each
   ag2o fill runs in this process with imports read from the include
   directories and the file's own directory; each Agda run is one
   [agda --interaction] process that loads the file and asks auto at every
   goal, timed with and without the auto commands. *)

let read path = In_channel.with_open_bin path In_channel.input_all

let loader roots =
  Check.resolve_import ~roots ~read:(fun path ->
      if Sys.file_exists path then
        Check.Loaded (path, Source.of_string (read path), Check.No_library)
      else Check.Missing)

let milliseconds start = (Unix.gettimeofday () -. start) *. 1000.

type outcome = {
  line : int;
  millis : float;
  fills : string list;
  rejected : int;
  reasons : string list;
  exhausted : bool;
  error : string option;
}

let outcome ~line ~millis = function
  | Ok (result : Fill.t) ->
      let reason (rejection : Fill.rejection) =
        rejection.candidate ^ ": " ^ rejection.reason
      in
      {
        line;
        millis;
        fills =
          List.map (fun (fill : Fill.fill) -> fill.expression) result.fills;
        rejected = List.length result.rejected;
        reasons = List.map reason result.rejected;
        exhausted = result.exhausted;
        error = None;
      }
  | Error (diagnostic : Check.diagnostic) ->
      {
        line;
        millis;
        fills = [];
        rejected = 0;
        reasons = [];
        exhausted = false;
        error = Some diagnostic.message;
      }

let fill_goals ~includes path =
  let source = Source.of_string (read path) in
  match Check.scan ~path source with
  | Error diagnostic -> Error diagnostic.message
  | Ok tokens ->
      let roots = Filename.dirname path :: includes in
      let fill (goal : Fill.goal) =
        let start = Unix.gettimeofday () in
        let load = loader roots in
        let result =
          Fill.run ~path
            ~check:(Fill.checker ~path ~load ())
            source ~offset:goal.start
        in
        let millis = milliseconds start in
        outcome ~line:(Lex.line tokens goal.token) ~millis result
      in
      Ok (List.map fill (Fill.goals tokens))

(* One interaction process: load, then auto at goals [0, count). *)
let agda_session ~agda ~includes path ~count =
  let quoted = Printf.sprintf "%S" path in
  let commands =
    Printf.sprintf "IOTCM %s None Indirect (Cmd_load %s [])\n" quoted quoted
    :: List.init count (fun goal ->
           Printf.sprintf
             "IOTCM %s None Indirect (Cmd_autoOne AsIs %d noRange \"\")\n"
             quoted goal)
  in
  let arguments =
    Array.of_list
      (agda :: "--interaction" :: "--no-libraries" :: "-i"
     :: Filename.dirname path
      :: List.concat_map (fun dir -> [ "-i"; dir ]) includes)
  in
  let start = Unix.gettimeofday () in
  let output, input = Unix.open_process_args agda arguments in
  List.iter (output_string input) commands;
  close_out input;
  let text = In_channel.input_all output in
  ignore (Unix.close_process (output, input));
  (milliseconds start, text)

(* The text Agda gave each goal, from [(agda2-give-action N "text")]. *)
let gives text =
  let marker = "(agda2-give-action " in
  let rec scan from found =
    match String.index_from_opt text from '(' with
    | None -> found
    | Some at ->
        if
          at + String.length marker <= String.length text
          && String.sub text at (String.length marker) = marker
        then
          let rest = at + String.length marker in
          let space = String.index_from text rest ' ' in
          let goal = int_of_string (String.sub text rest (space - rest)) in
          let close = String.index_from text space '\n' in
          let given = String.sub text (space + 1) (close - space - 2) in
          scan close
            (( goal,
               Scanf.unescaped (String.sub given 1 (String.length given - 2)) )
            :: found)
        else scan (at + 1) found
  in
  scan 0 []

(* What auto gave each goal, and its time beyond loading the file. *)
let agda_auto ~includes path ~count = function
  | None -> ([], 0.)
  | Some agda ->
      let load, _ = agda_session ~agda ~includes path ~count:0 in
      let total, text = agda_session ~agda ~includes path ~count in
      (gives text, total -. load)

(* One table cell: Agda breaks long terms over lines. *)
let cell text =
  String.split_on_char '\n' text
  |> List.map String.trim |> String.concat " " |> String.split_on_char '|'
  |> String.concat "\\|"

let print_header () =
  print_endline
    "| File | Line | ag2o ms | ag2o fill | fills | rejected | Agda auto |";
  print_endline "| --- | ---: | ---: | --- | ---: | ---: | --- |"

let print_row path outcome ~agda_text =
  let answer =
    match (outcome.fills, outcome.error) with
    | fill :: _, _ -> fill
    | [], Some error -> "error: " ^ error
    | [], None -> if outcome.exhausted then "none (budget)" else "none"
  in
  Printf.printf "| %s | %d | %.1f | %s | %d | %d | %s |\n"
    (Filename.basename path) outcome.line outcome.millis (cell answer)
    (List.length outcome.fills)
    outcome.rejected (cell agda_text)

type totals = {
  mutable goals : int;
  mutable solved : int;
  mutable millis : float;
  mutable agda_solved : int;
  mutable agda_millis : float;
}

let compare_file ~agda ~includes ~verbose totals path =
  match fill_goals ~includes path with
  | Error message -> Printf.printf "| %s | | | %s | | | |\n" path message
  | Ok outcomes ->
      let agda_gives, agda_millis =
        agda_auto ~includes path ~count:(List.length outcomes) agda
      in
      totals.agda_millis <- totals.agda_millis +. agda_millis;
      List.iteri
        (fun index (outcome : outcome) ->
          totals.goals <- totals.goals + 1;
          totals.millis <- totals.millis +. outcome.millis;
          if outcome.fills <> [] then totals.solved <- totals.solved + 1;
          let agda_text =
            match List.assoc_opt index agda_gives with
            | Some text ->
                totals.agda_solved <- totals.agda_solved + 1;
                text
            | None -> if agda = None then "" else "no solution"
          in
          print_row path outcome ~agda_text;
          if verbose then List.iter prerr_endline outcome.reasons)
        outcomes

let () =
  let agda = ref None and includes = ref [] and files = ref [] in
  let verbose = ref false in
  Arg.parse
    [
      ("--agda", Arg.String (fun path -> agda := Some path), "pinned Agda");
      ("--verbose", Arg.Set verbose, "print rejected proposals");
      ( "--include",
        Arg.String (fun dir -> includes := !includes @ [ dir ]),
        "include directory" );
    ]
    (fun file -> files := !files @ [ file ])
    "synthesis [--agda AGDA] [--include DIR]... FILE...";
  let totals =
    { goals = 0; solved = 0; millis = 0.; agda_solved = 0; agda_millis = 0. }
  in
  print_header ();
  List.iter
    (compare_file ~agda:!agda ~includes:!includes ~verbose:!verbose totals)
    !files;
  Printf.printf
    "\n\
     ag2o filled %d of %d goals in %.0f ms; Agda auto filled %d in %.0f ms \
     beyond loading.\n"
    totals.solved totals.goals totals.millis totals.agda_solved
    totals.agda_millis
