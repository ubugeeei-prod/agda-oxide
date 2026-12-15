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

let test_activity ?(completed = false) progress name =
  let counts =
    Printf.sprintf "%d %s · %d passed" progress.suites
      (if progress.suites = 1 then "group" else "groups")
      progress.tests
  in
  (if completed && progress.mode = Rich && progress.interactive then
     let now = progress.clock () in
     if now -. progress.checkpoint >= 2. then (
       clear progress;
       let group = activity_name name 36 in
       progress.write ("  " ^ counts ^ " · " ^ group ^ "\n");
       progress.checkpoint <- now;
       progress.refreshed <- neg_infinity));
  activity progress counts name

let update progress ~completed ~total name =
  activity progress (Printf.sprintf "%d/%d checked" completed total) name

let start ?(announce = true) ?since progress label =
  clear progress;
  Buffer.clear progress.stdout;
  Buffer.clear progress.stderr;
  progress.label <- label;
  progress.started <-
    (match since with Some time -> time | None -> progress.clock ());
  progress.refreshed <- neg_infinity;
  progress.checkpoint <- neg_infinity;
  progress.suites <- 0;
  progress.tests <- 0;
  if announce then
    let heading = marker progress "36" "›" ^ label in
    if progress.interactive && progress.mode = Rich then draw progress heading
    else progress.write (heading ^ "\n")

let named_count text =
  match List.rev (String.split_on_char ' ' text) with
  | "passed" :: "cases" :: "named" :: count :: _ -> Some count
  | _ -> None

let count_cases text =
  String.split_on_char '\n' text
  |> List.fold_left
       (fun count line ->
         match Option.bind (named_count line) int_of_string_opt with
         | Some number -> count + number
         | None -> count)
       0

let line progress text =
  let text = String.trim text in
  match named_count text with
  | Some count -> (
      match (int_of_string_opt count, String.index_opt text ':') with
      | Some count, Some colon
        when count >= 0 && count <= max_int - progress.tests ->
          progress.suites <- progress.suites + 1;
          progress.tests <- progress.tests + count;
          test_activity ~completed:true progress (String.sub text 0 colon)
      | _ -> ())
  | None ->
      if String.starts_with ~prefix:"test: " text && progress.interactive then
        test_activity progress (String.sub text 6 (String.length text - 6))

let feed progress stream chunk =
  let pending =
    if stream = Exec.Stdout then progress.stdout else progress.stderr
  in
  String.iter
    (fun byte ->
      if byte = '\n' then (
        line progress (Buffer.contents pending);
        Buffer.clear pending)
      else if Buffer.length pending < 4096 then Buffer.add_char pending byte)
    chunk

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

let diagnostic_offset text =
  let length = String.length text in
  let matches offset marker =
    let size = String.length marker in
    let rec equal index =
      index = size
      || (text.[offset + index] = marker.[index] && equal (index + 1))
    in
    size <= length - offset && equal 0
  in
  let rec find start =
    if List.exists (matches start) diagnostic_markers then Some start
    else
      match String.index_from_opt text start '\n' with
      | Some stop -> find (stop + 1)
      | None -> None
  in
  find 0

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
  match diagnostic_offset stderr with
  | Some start -> slice stderr start limit
  | None -> (
      match diagnostic_offset stdout with
      | Some start -> slice stdout start limit
      | None ->
          let remaining = limit - min limit (String.length stderr) in
          tail stdout remaining ^ tail stderr limit)
