type mode = Rich | Compact
type color = Auto | Always | Never

let color_enabled preference ~interactive ~no_color ~term =
  match preference with
  | Always -> true
  | Never -> false
  | Auto -> interactive && (not no_color) && term <> Some "dumb"

type t = {
  mode : mode;
  interactive : bool;
  color : bool;
  write : string -> unit;
  clock : unit -> float;
  stdout : Buffer.t;
  stderr : Buffer.t;
  mutable label : string;
  mutable started : float;
  mutable suites : int;
  mutable tests : int;
  mutable active : string option;
  mutable latest_test : string option;
  mutable refreshed : float;
  mutable checkpoint : float;
}

let create ?(clock = Unix.gettimeofday) ~mode ~interactive ~color ~write () =
  {
    mode;
    interactive;
    color;
    write;
    clock;
    stdout = Buffer.create 128;
    stderr = Buffer.create 128;
    label = "";
    started = 0.;
    suites = 0;
    tests = 0;
    active = None;
    latest_test = None;
    refreshed = neg_infinity;
    checkpoint = neg_infinity;
  }

let marker progress code symbol =
  if progress.color then "\027[" ^ code ^ "m" ^ symbol ^ "\027[0m "
  else symbol ^ " "

let clear progress =
  if Option.is_some progress.active then (
    progress.write "\r\027[2K";
    progress.active <- None)

let draw progress text =
  if progress.active <> Some text then (
    clear progress;
    progress.write text;
    progress.active <- Some text)

let safe text =
  String.map
    (fun byte -> if Char.code byte < 32 || byte = '\127' then ' ' else byte)
    text

(* At most [limit] bytes of [text], never ending inside a UTF-8 sequence. *)
let utf8_prefix text limit =
  let rec boundary index =
    if
      index > 0
      && index < String.length text
      && Char.code text.[index] land 0xc0 = 0x80
    then boundary (index - 1)
    else index
  in
  String.sub text 0 (boundary (min limit (String.length text)))

let activity_name name limit =
  let label = safe name in
  if limit <= 3 then ""
  else if String.length label <= limit then label
  else utf8_prefix label (limit - 3) ^ "…"

let activity progress detail name =
  if progress.mode = Rich then
    let now = progress.clock () in
    let interval = if progress.interactive then 0.1 else 1. in
    if now -. progress.refreshed >= interval then (
      let summary =
        if progress.interactive then progress.label ^ " · " ^ detail else detail
      in
      let limit = min 28 (66 - String.length summary) in
      let label = activity_name name limit in
      let status = if label = "" then summary else summary ^ " · " ^ label in
      if progress.interactive then
        draw progress (marker progress "36" "›" ^ status)
      else progress.write ("  " ^ status ^ "\n");
      progress.refreshed <- now)

let case_label name =
  let separator = "/ should " in
  match String.index_opt name '/' with
  | None -> name
  | Some index ->
      let suffix = String.sub name index (String.length name - index) in
      if String.starts_with ~prefix:separator suffix then
        let start = String.length separator in
        String.sub name 0 index ^ "/ "
        ^ String.sub suffix start (String.length suffix - start)
      else name

(* Keep the input visible in the single-line budget. The raw logs retain
   the full test description, including the fixture's source root. *)
let test_label name =
  match String.split_on_char ' ' name with
  | "owned" :: "fixture" :: "dumps" :: "/" :: "should" :: "match" :: "the"
    :: kind
    :: [ "dump"; "of"; path ] ->
      kind ^ " / " ^ Filename.basename path
  | "pinned" :: "source" :: "conformance" :: shard :: "/" :: "should" :: rest
    -> (
      match List.rev rest with
      | path :: "for" :: _ -> shard ^ " / " ^ Filename.basename path
      | _ -> case_label name)
  | _ -> case_label name

let native_tick progress =
  if progress.mode = Rich then
    let now = progress.clock () in
    let interval = if progress.interactive then 0.25 else 5. in
    if now -. progress.refreshed >= interval then (
      let elapsed = max 0 (int_of_float (now -. progress.started)) in
      let detail =
        match progress.latest_test with
        | None -> "Preparing test targets"
        | Some _ when progress.suites = 0 -> "Running tests"
        | Some _ ->
            let tests = if progress.tests = 1 then "test" else "tests" in
            let groups = if progress.suites = 1 then "group" else "groups" in
            Printf.sprintf "%d %s passed · %d %s" progress.tests tests
              progress.suites groups
      in
      let summary =
        Printf.sprintf "%02d:%02d · %s" (elapsed / 60) (elapsed mod 60) detail
      in
      let status =
        match progress.latest_test with
        | None -> summary
        | Some name -> (
            match
              activity_name (test_label name) (76 - String.length summary)
            with
            | "" -> summary
            | label -> summary ^ " · " ^ label)
      in
      if progress.interactive then (
        if now -. progress.checkpoint >= 10. then (
          clear progress;
          progress.write ("  " ^ status ^ "\n");
          progress.checkpoint <- now);
        draw progress ("  " ^ status))
      else progress.write ("  " ^ status ^ "\n");
      progress.refreshed <- now)

let update progress ~completed ~total name =
  activity progress (Printf.sprintf "%d/%d checked" completed total) name

let start ?(announce = true) ?(persistent = false) ?since progress label =
  clear progress;
  Buffer.clear progress.stdout;
  Buffer.clear progress.stderr;
  progress.label <- label;
  progress.started <-
    (match since with Some time -> time | None -> progress.clock ());
  progress.refreshed <- neg_infinity;
  progress.checkpoint <- progress.started;
  progress.latest_test <- None;
  progress.suites <- 0;
  progress.tests <- 0;
  if announce then
    let heading = marker progress "36" "›" ^ label in
    if progress.interactive && progress.mode = Rich && not persistent then
      draw progress heading
    else progress.write (heading ^ "\n")

let named_count text =
  let suffix = " named cases passed" in
  if String.ends_with ~suffix text then
    let stop = String.length text - String.length suffix in
    let start =
      match String.rindex_from_opt text (stop - 1) ' ' with
      | Some index -> index + 1
      | None -> 0
    in
    int_of_string_opt (String.sub text start (stop - start))
  else None

let count_cases text =
  String.split_on_char '\n' text
  |> List.fold_left
       (fun count line -> count + Option.value ~default:0 (named_count line))
       0

let belongs_to_group name group =
  let n = String.length group in
  String.length name >= n + 3
  && String.starts_with ~prefix:group name
  && name.[n] = ' '
  && name.[n + 1] = '/'
  && name.[n + 2] = ' '

let line progress text =
  let text = String.trim text in
  match named_count text with
  | Some count when count >= 0 && count <= max_int - progress.tests -> (
      match String.index_opt text ':' with
      | Some colon -> (
          progress.suites <- progress.suites + 1;
          progress.tests <- progress.tests + count;
          (* A case and its completion often arrive in the same read. *)
          if progress.mode = Rich then
            let group = String.sub text 0 colon in
            match progress.latest_test with
            | Some name when belongs_to_group name group -> ()
            | _ -> progress.latest_test <- Some group)
      | None -> ())
  | _ ->
      if progress.mode = Rich && String.starts_with ~prefix:"test: " text then
        progress.latest_test <-
          Some (String.sub text 6 (String.length text - 6))

let feed progress stream chunk =
  let pending =
    if stream = Exec.Stdout then progress.stdout else progress.stderr
  in
  let add first last =
    Buffer.add_substring pending chunk first
      (min (last - first) (4096 - Buffer.length pending))
  in
  let rec lines first =
    match String.index_from_opt chunk first '\n' with
    | None -> add first (String.length chunk)
    | Some last ->
        add first last;
        line progress (Buffer.contents pending);
        Buffer.clear pending;
        lines (last + 1)
  in
  lines 0

let finish ?(detail = "") ?(empty_detail = "") progress =
  List.iter
    (fun pending ->
      if Buffer.length pending > 0 then (
        line progress (Buffer.contents pending);
        Buffer.clear pending))
    [ progress.stdout; progress.stderr ];
  clear progress;
  let detail =
    if detail <> "" then " · " ^ detail
    else if progress.suites = 0 then
      if empty_detail = "" then "" else " · " ^ empty_detail
    else
      Printf.sprintf " · %d %s · %d %s" progress.suites
        (if progress.suites = 1 then "group" else "groups")
        progress.tests
        (if progress.tests = 1 then "test" else "tests")
  in
  progress.write
    (marker progress "32" "✓"
    ^ Printf.sprintf "%s%s · %.2fs\n" progress.label detail
        (max 0. (progress.clock () -. progress.started)))

let fail progress =
  clear progress;
  progress.write (marker progress "31" "✗" ^ progress.label ^ "\n")

let diagnostic_markers =
  [ "Error:"; "Error ("; "Fatal error:"; "error:"; "error["; "error · " ]

let diagnostic_offset ~limit text =
  let length = String.length text in
  let matches offset marker =
    let size = String.length marker in
    let rec equal index =
      index = size
      || (text.[offset + index] = marker.[index] && equal (index + 1))
    in
    size <= length - offset && equal 0
  in
  (* A compiler location can be followed by numbered source lines and a
     caret underline. Never borrow the location of an earlier warning. *)
  let source_line start stop =
    let rec skip index =
      if index = stop then false
      else
        match text.[index] with
        | ' ' | '0' .. '9' -> skip (index + 1)
        | '|' | '^' -> true
        | _ -> false
    in
    skip start
  in
  let rec find location start =
    let stop = String.index_from_opt text start '\n' in
    if List.exists (matches start) diagnostic_markers then
      match location with
      | Some first
        when matches start "Error"
             && (match stop with None -> length | Some i -> i + 1) - first
                <= limit ->
          Some first
      | _ -> Some start
    else
      match stop with
      | None -> None
      | Some stop ->
          let location =
            if matches start "File \"" && text.[stop - 1] = ':' then Some start
            else if Option.is_some location && source_line start stop then
              location
            else None
          in
          find location (stop + 1)
  in
  find None 0

let failure_excerpt ~limit ~stdout ~stderr =
  let limit = max 0 limit in
  let slice text start count =
    let length = String.length text in
    let continuation index =
      index < length && Char.code text.[index] land 0xc0 = 0x80
    in
    let stop = start + min count (length - start) in
    let rec first index =
      if index < stop && continuation index then first (index + 1) else index
    in
    let start = first start in
    let rec last index =
      if index > start && continuation index then last (index - 1) else index
    in
    String.sub text start (last stop - start)
  in
  let tail text count = slice text (max 0 (String.length text - count)) count in
  match diagnostic_offset ~limit stderr with
  | Some start -> slice stderr start limit
  | None -> (
      match diagnostic_offset ~limit stdout with
      | Some start -> slice stdout start limit
      | None ->
          let remaining = limit - min limit (String.length stderr) in
          tail stdout remaining ^ tail stderr limit)
