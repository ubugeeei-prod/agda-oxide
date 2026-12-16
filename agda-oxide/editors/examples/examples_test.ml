(* Every hole of the interactive examples, driven through the language server
   as an editor drives it. For each hole the suite records the goal and
   context that ag2o/goals reports, the result of the command the example's
   narrative asks for, and the fills of ag2o/fills, and compares them with
   pinned Agda 2.8.0's goal display and auto. It requires that every documented
   solution checks, that every narrated command succeeds, and that auto still
   fills every hole where examples.json claims it does. The observations are
   snapshots below .snap/, so an improved search or display shows as a reviewed
   snapshot change (./x snap). With AGX_EXAMPLES_SOLVED naming a directory, the
   solved modules are written there, for a check with Agda itself. *)

module Example = Examples_data_test

let describe, require = Test.(describe, require)
let read path = In_channel.with_open_bin path In_channel.input_all
let examples = Example.parse (read "examples.json")
let problems = ref []
let problem text = problems := text :: !problems

(* A session of the browser's language server, as the playground uses it,
   with one document open. *)
let next_id = ref 0

let call session method_ params =
  incr next_id;
  let id = !next_id in
  let step =
    Lsp.handle session
      (Json.object_
         [
           ("jsonrpc", Json.string "2.0");
           ("id", Json.int id);
           ("method", Json.string method_);
           ("params", params);
         ])
  in
  let reply =
    List.find_opt
      (fun message -> Json.member message "id" = Some (Json.int id))
      step.messages
  in
  match reply with
  | None -> Error "no reply"
  | Some reply -> (
      match (Json.member reply "result", Json.member reply "error") with
      | Some result, None -> Ok result
      | _, Some error ->
          Error (Option.value ~default:"error" (Example.text error "message"))
      | None, None -> Error "empty reply")

let uri name = "file:///" ^ name ^ ".agda"
let document name = Json.object_ [ ("uri", Json.string (uri name)) ]

(* Open [text] in a fresh session; return the session and the diagnostics
   published for it. *)
let open_ name text =
  let session = Lsp.create () in
  ignore
    (call session "initialize"
       (Json.object_ [ ("capabilities", Json.object_ []) ]));
  let step =
    Lsp.handle session
      (Json.object_
         [
           ("jsonrpc", Json.string "2.0");
           ("method", Json.string "textDocument/didOpen");
           ( "params",
             Json.object_
               [
                 ( "textDocument",
                   Json.object_
                     [
                       ("uri", Json.string (uri name));
                       ("languageId", Json.string "agda");
                       ("version", Json.int 1);
                       ("text", Json.string text);
                     ] );
               ] );
         ])
  in
  let diagnostics =
    List.concat_map
      (fun message ->
        match Example.path message [ "params"; "diagnostics" ] with
        | Some (Json.Array diagnostics) -> diagnostics
        | _ -> [])
      step.messages
  in
  (session, diagnostics)

let goals_of session name =
  match
    call session "ag2o/goals" (Json.object_ [ ("textDocument", document name) ])
  with
  | Ok result -> (
      match Json.member result "goals" with
      | Some (Json.Array goals) -> goals
      | _ -> Test.fail "ag2o/goals has no goal list")
  | Error message -> Test.fail ("ag2o/goals: " ^ message)

(* A goal's position, display and context as Agda's goal buffer lists them. *)
let start goal =
  match Example.path goal [ "range"; "start" ] with
  | Some start -> start
  | None -> Test.fail "goal without a range"

let position goal =
  let start = start goal in
  ( Option.get (Example.number start "line"),
    Option.get (Example.number start "character") )

let display value = Option.value ~default:"" (Example.text value "text")

let goal_type goal =
  match Json.member goal "type" with Some value -> display value | None -> ""

let context goal =
  match Json.member goal "context" with
  | Some (Json.Array entries) ->
      List.map
        (fun entry ->
          let name = Option.value ~default:"_" (Example.text entry "name") in
          let type_ =
            match Json.member entry "type" with
            | Some t -> display t
            | None -> ""
          in
          let value =
            match Json.member entry "value" with
            | Some value -> " = " ^ display value
            | None -> ""
          in
          let hidden =
            match Json.member entry "hidden" with
            | Some (Json.Bool true) -> " (not in scope)"
            | _ -> ""
          in
          name ^ " : " ^ type_ ^ value ^ hidden)
        entries
  | _ -> []

(* The text a command writes, or why it refused. *)
let new_text result =
  match Example.path result [ "edit"; "documentChanges" ] with
  | Some (Json.Array changes) ->
      Ok
        (String.concat "\n"
           (List.concat_map
              (fun change ->
                match Json.member change "edits" with
                | Some (Json.Array edits) ->
                    List.filter_map (fun e -> Example.text e "newText") edits
                | _ -> [])
              changes))
  | _ -> Error "no edit"

let command session name goal (hole : Example.hole) verb =
  let arguments =
    [
      ("uri", Json.string (uri name));
      ("version", Json.int 1);
      ("goal", Json.string (Option.value ~default:"" (Example.text goal "id")));
    ]
    @
    match hole.expression with
    | Some expression -> [ ("expression", Json.string expression) ]
    | None -> []
  in
  call session "workspace/executeCommand"
    (Json.object_
       [
         ("command", Json.string ("ag2o." ^ verb));
         ("arguments", Json.array [ Json.object_ arguments ]);
       ])
  |> Fun.flip Result.bind new_text

type fills = { found : string list; exhausted : bool; stopped : string option }

let fills session name goal =
  let line, character = position goal in
  match
    call session "ag2o/fills"
      (Json.object_
         [
           ("textDocument", document name);
           ( "position",
             Json.object_
               [ ("line", Json.int line); ("character", Json.int character) ] );
         ])
  with
  | Error message -> { found = []; exhausted = false; stopped = Some message }
  | Ok result ->
      {
        found =
          (match Json.member result "fills" with
          | Some (Json.Array fills) ->
              List.filter_map (fun fill -> Example.text fill "text") fills
          | _ -> []);
        exhausted =
          (match Json.member result "exhausted" with
          | Some (Json.Bool true) -> true
          | _ -> false);
        stopped = Example.text result "error";
      }

(* The module with every hole replaced by its documented solution. *)
let solved source goals (holes : Example.hole list) =
  let edits =
    List.map2
      (fun goal (hole : Example.hole) ->
        let start_line, start_character = position goal in
        let end_ = Option.get (Example.path goal [ "range"; "end" ]) in
        let first =
          Example.offset source ~line:start_line ~character:start_character
        in
        let last =
          Example.offset source
            ~line:(Option.get (Example.number end_ "line"))
            ~character:(Option.get (Example.number end_ "character"))
        in
        match hole.solution with
        | Example.Replace text -> (first, last, text)
        | Example.Clauses text ->
            let line_start =
              Example.offset source ~line:start_line ~character:0
            in
            let line_end =
              match String.index_from_opt source last '\n' with
              | Some newline -> newline
              | None -> String.length source
            in
            (line_start, line_end, text))
      goals holes
  in
  List.fold_left
    (fun text (first, last, replacement) ->
      String.sub text 0 first ^ replacement
      ^ String.sub text last (String.length text - last))
    source
    (List.sort (fun (a, _, _) (b, _, _) -> compare b a) edits)

let errors diagnostics =
  List.filter_map
    (fun diagnostic ->
      match Example.number diagnostic "severity" with
      | Some 1 ->
          let line =
            Option.value ~default:0
              (Option.bind
                 (Example.path diagnostic [ "range"; "start" ])
                 (fun start -> Example.number start "line"))
          in
          Some
            (Printf.sprintf "line %d: %s" (line + 1)
               (Option.value ~default:"" (Example.text diagnostic "message")))
      | _ -> None)
    diagnostics

let tally = Example.empty_tally ()

let drive (example : Example.example) =
  let name = example.name in
  let source = read (name ^ ".agda") in
  let session, _ = open_ name source in
  let goals = goals_of session name in
  if List.length goals <> List.length example.holes then
    problem
      (Printf.sprintf "%s: %d goals but %d holes in examples.json" name
         (List.length goals)
         (List.length example.holes))
  else
    let report = Buffer.create 4096 in
    let line text =
      Buffer.add_string report text;
      Buffer.add_char report '\n'
    in
    line ("# " ^ name);
    List.iteri
      (fun index (goal, (hole : Example.hole)) ->
        let goal_line, _ = position goal in
        let where = Printf.sprintf "%s hole %d" name index in
        line "";
        line
          (Printf.sprintf "## hole %d, line %d%s" index (goal_line + 1)
             (match hole.command with Some verb -> ", " ^ verb | None -> ""));
        let shown_type = goal_type goal and shown_context = context goal in
        line ("goal: " ^ shown_type);
        List.iter (fun entry -> line ("  " ^ entry)) shown_context;
        (match hole.agda with
        | Some agda ->
            let same_goal = agda.goal = shown_type in
            let same_context = agda.context = shown_context in
            Example.count_display tally ~same:(same_goal && same_context);
            if same_goal && same_context then line "agda: same goal and context"
            else (
              if not same_goal then line ("agda goal: " ^ agda.goal);
              if not same_context then (
                line "agda context:";
                List.iter (fun entry -> line ("  " ^ entry)) agda.context))
        | None -> ());
        (match hole.command with
        | Some verb -> (
            match (command session name goal hole verb, hole.gap) with
            | Ok text, gap ->
                line (verb ^ ":");
                List.iter
                  (fun text -> line ("  " ^ text))
                  (String.split_on_char '\n' text);
                if Option.is_some gap then
                  problem
                    (Printf.sprintf "%s: %s now succeeds; remove its gap" where
                       verb)
            | Error message, Some gap ->
                line (Printf.sprintf "%s fails, a known gap: %s" verb gap);
                line ("  " ^ message)
            | Error message, None ->
                line (verb ^ " fails: " ^ message);
                problem (Printf.sprintf "%s: %s fails: %s" where verb message))
        | None -> ());
        let fills = fills session name goal in
        let first =
          match fills.found with first :: _ -> Some first | [] -> None
        in
        line
          ("auto: "
          ^ (match fills.found with
            | [] -> "nothing"
            | found ->
                String.concat " | " (List.filteri (fun i _ -> i < 3) found))
          ^ (if fills.exhausted then " (budget exhausted)" else "")
          ^ match fills.stopped with Some why -> " (" ^ why ^ ")" | None -> "");
        (match hole.agda with
        | Some agda ->
            line ("agda auto: " ^ Option.value ~default:"nothing" agda.auto);
            Example.count_auto tally ~name:where ~ag2o:(Option.is_some first)
              ~agda:(Option.is_some agda.auto)
        | None -> ());
        if hole.auto && Option.is_none first then
          problem (where ^ ": auto finds no fill, but examples.json claims one"))
      (List.combine goals example.holes);
    let solution = solved source goals example.holes in
    (* To check the solutions with Agda too, name a directory for them. *)
    (match Sys.getenv_opt "AGX_EXAMPLES_SOLVED" with
    | Some directory when directory <> "" ->
        Out_channel.with_open_bin
          (Filename.concat directory (name ^ ".agda"))
          (fun channel -> Out_channel.output_string channel solution)
    | _ -> ());
    let checked, diagnostics = open_ name solution in
    (match (errors diagnostics, goals_of checked name) with
    | [], [] -> ()
    | found, remaining ->
        problem
          (Printf.sprintf "%s: the solved module does not check: %s%s" name
             (String.concat "; " found)
             (if remaining = [] then ""
              else Printf.sprintf " (%d goals left)" (List.length remaining))));
    let file = ".snap/" ^ name ^ ".snap" in
    match
      Snap.check ~file
        ~path:("agda-oxide/editors/examples/" ^ file)
        (Buffer.contents report)
    with
    | () -> ()
    | exception Failure message -> problem message

let () =
  describe "interactive examples" @@ fun it ->
  it "should describe exactly the example modules of the directory" (fun () ->
      let modules =
        Sys.readdir "." |> Array.to_list
        |> List.filter (fun file -> Filename.check_suffix file ".agda")
        |> List.map Filename.chop_extension
        |> List.sort compare
      in
      Test.assert_eq ~show:(String.concat ", ") ~expected:modules
        (List.sort compare
           (List.map (fun (example : Example.example) -> example.name) examples)));
  List.iter
    (fun (example : Example.example) ->
      it ("should drive every hole of " ^ example.name) (fun () ->
          drive example))
    examples;
  it "should keep the scoreboard against Agda 2.8.0" (fun () ->
      match
        Snap.check ~file:".snap/summary.snap"
          ~path:"agda-oxide/editors/examples/.snap/summary.snap"
          (Example.summary tally ~examples:(List.length examples))
      with
      | () -> ()
      | exception Failure message -> problem message);
  it "should keep every documented solution, command and auto claim" (fun () ->
      require (!problems = []) (String.concat "\n" (List.rev !problems)))
