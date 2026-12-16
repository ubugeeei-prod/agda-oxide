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

let fill_goals ~includes path =
  let source = Source.of_string (read path) in
  match Check.scan ~path source with
  | Error diagnostic -> Error diagnostic.message
  | Ok tokens ->
      let roots = Filename.dirname path :: includes in
      Ok
        (List.map
           (fun (goal : Fill.goal) ->
             let start = Unix.gettimeofday () in
             let load = loader roots in
             let result =
               Fill.run ~path
                 ~check:(Fill.checker ~path ~load ())
                 source ~offset:goal.start
             in
             let millis = milliseconds start in
             let line = Lex.line tokens goal.token in
             match result with
             | Ok result ->
                 {
                   line;
                   millis;
                   fills =
                     List.map
                       (fun (fill : Fill.fill) -> fill.expression)
                       result.fills;
                   rejected = List.length result.rejected;
                   reasons =
                     List.map
                       (fun (rejection : Fill.rejection) ->
                         rejection.candidate ^ ": " ^ rejection.reason)
                       result.rejected;
                   exhausted = result.exhausted;
                   error = None;
                 }
             | Error diagnostic ->
                 {
                   line;
                   millis;
                   fills = [];
                   rejected = 0;
                   reasons = [];
                   exhausted = false;
                   error = Some diagnostic.message;
                 })
           (Fill.goals tokens))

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

(* One table cell: Agda breaks long terms over lines. *)
let cell text =
  String.split_on_char '\n' text
  |> List.map String.trim |> String.concat " " |> String.split_on_char '|'
  |> String.concat "\\|"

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
  let solved = ref 0 and agda_solved = ref 0 and goals = ref 0 in
  let ag2o_millis = ref 0. and agda_auto_millis = ref 0. in
  print_endline
    "| File | Line | ag2o ms | ag2o fill | fills | rejected | Agda auto |";
  print_endline "| --- | ---: | ---: | --- | ---: | ---: | --- |";
  List.iter
    (fun path ->
      match fill_goals ~includes:!includes path with
      | Error message -> Printf.printf "| %s | | | %s | | | |\n" path message
      | Ok outcomes ->
          let count = List.length outcomes in
          let agda_gives, auto_millis =
            match !agda with
            | None -> ([], 0.)
            | Some agda ->
                let load, _ =
                  agda_session ~agda ~includes:!includes path ~count:0
                in
                let total, text =
                  agda_session ~agda ~includes:!includes path ~count
                in
                (gives text, total -. load)
          in
          agda_auto_millis := !agda_auto_millis +. auto_millis;
          List.iteri
            (fun index outcome ->
              incr goals;
              ag2o_millis := !ag2o_millis +. outcome.millis;
              if outcome.fills <> [] then incr solved;
              let agda_text =
                match List.assoc_opt index agda_gives with
                | Some text ->
                    incr agda_solved;
                    text
                | None -> if !agda = None then "" else "no solution"
              in
              Printf.printf "| %s | %d | %.1f | %s | %d | %d | %s |\n"
                (Filename.basename path) outcome.line outcome.millis
                (cell
                   (match (outcome.fills, outcome.error) with
                   | fill :: _, _ -> fill
                   | [], Some error -> "error: " ^ error
                   | [], None ->
                       if outcome.exhausted then "none (budget)" else "none"))
                (List.length outcome.fills)
                outcome.rejected (cell agda_text);
              if !verbose then List.iter prerr_endline outcome.reasons)
            outcomes)
    !files;
  Printf.printf
    "\n\
     ag2o filled %d of %d goals in %.0f ms; Agda auto filled %d in %.0f ms \
     beyond loading.\n"
    !solved !goals !ag2o_millis !agda_solved !agda_auto_millis
