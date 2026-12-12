let field value name =
  match Json.member value name with
  | Some value -> value
  | None -> invalid_arg ("Dashboard: missing " ^ name)

let nonnegative name value =
  match Json.integer value with
  | Some n when n >= 0 -> n
  | _ -> invalid_arg ("Dashboard: invalid " ^ name)

let integer value name = nonnegative name (field value name)

let string value name =
  match field value name with
  | Json.String text -> text
  | _ -> invalid_arg ("Dashboard: invalid " ^ name)

let escape text =
  let buffer = Buffer.create (String.length text) in
  String.iter
    (function
      | '&' -> Buffer.add_string buffer "&amp;"
      | '<' -> Buffer.add_string buffer "&lt;"
      | '>' -> Buffer.add_string buffer "&gt;"
      | '"' -> Buffer.add_string buffer "&quot;"
      | '\'' -> Buffer.add_string buffer "&apos;"
      | byte -> Buffer.add_char buffer byte)
    text;
  Buffer.contents buffer

let median values =
  match List.sort Float.compare values with
  | [] -> invalid_arg "Dashboard: no samples"
  | values ->
      let size = List.length values in
      let middle = size / 2 in
      let upper = List.nth values middle in
      if size mod 2 = 0 then (List.nth values (middle - 1) +. upper) /. 2.
      else upper

let serial_comparison csv =
  let module Pairs = Map.Make (Int) in
  let append pairs line =
    match String.split_on_char ',' line with
    | [ "properties_32"; pair; order; variant; wall; _; _; _ ] -> (
        match (int_of_string_opt pair, Int64.of_string_opt wall) with
        | Some pair, Some wall when pair > 0 && wall > 0L ->
            let build =
              match variant with
              | "before" -> `Before
              | "after" -> `After
              | _ -> invalid_arg "Dashboard: unknown serial sample variant"
            in
            let sample = Some (build, Int64.to_float wall) in
            let insert slots =
              let first, second = Option.value ~default:(None, None) slots in
              match (order, first, second) with
              | "1", None, _ -> Some (sample, second)
              | "2", _, None -> Some (first, sample)
              | _ -> invalid_arg "Dashboard: invalid serial sample order"
            in
            Pairs.update pair insert pairs
        | _ -> invalid_arg "Dashboard: invalid serial measurement")
    | "properties_32" :: _ -> invalid_arg "Dashboard: malformed serial sample"
    | _ -> pairs
  in
  (* Either build can run first. Pair by the recorded execution slots,
     independently of the order in which the CSV rows are stored. *)
  let collect _ slots (before, after) =
    match slots with
    | Some (`Before, old), Some (`After, now)
    | Some (`After, now), Some (`Before, old) ->
        (old :: before, now :: after)
    | _ -> invalid_arg "Dashboard: unmatched serial samples"
  in
  match String.split_on_char '\n' csv with
  | "workload,pair,order,variant,wall_ns,instructions,cycles,peak_rss_bytes"
    :: rows ->
      let pairs = List.fold_left append Pairs.empty rows in
      let before, after = Pairs.fold collect pairs ([], []) in
      (median before, median after, Pairs.cardinal pairs)
  | _ -> invalid_arg "Dashboard: missing serial sample header"

let count value =
  let digits = string_of_int value in
  let size = String.length digits in
  let buffer = Buffer.create (size + (size / 3)) in
  String.iteri
    (fun index digit ->
      if index > 0 && (size - index) mod 3 = 0 then Buffer.add_char buffer ',';
      Buffer.add_char buffer digit)
    digits;
  Buffer.contents buffer

let seconds ns = Printf.sprintf "%.2f s" (ns /. 1e9)

(* Subtract nonnegative counts from the declared totals so a malformed report
   cannot wrap an accumulated sum back into range. *)
let consume remaining count =
  if count > remaining then
    invalid_arg "Dashboard: fixture counts exceed totals";
  remaining - count

let fixture_counts fixture =
  let total = integer fixture "total"
  and accepted = integer fixture "accepted" in
  if total = 0 then invalid_arg "Dashboard: empty fixture";
  let incomplete =
    consume (consume total accepted) (integer fixture "rejected")
  in
  let unclassified =
    List.fold_left
      (fun left key -> consume left (integer fixture key))
      incomplete
      [
        "resource";
        "io";
        "internal";
        "timeout";
        "output_limit";
        "process_failure";
      ]
  in
  if unclassified <> 0 then invalid_arg "Dashboard: missing fixture outcomes";
  (* Older reports omit this subset of accepted modules. *)
  let warnings = "accepted_with_warnings" in
  Option.iter
    (fun count ->
      if nonnegative warnings count > accepted then
        invalid_arg "Dashboard: inconsistent fixture warnings")
    (Json.member fixture warnings);
  (total, accepted, incomplete)

let reconcile_fixtures compatibility ~total ~accepted ~incomplete =
  match Json.member compatibility "fixtures" with
  | None -> ()
  | Some (Json.Array fixtures) ->
      let names = Hashtbl.create ~random:true 8 in
      let deduct (files, passes, pending) fixture =
        let name = string fixture "name" in
        if name = "" || Hashtbl.mem names name then
          invalid_arg "Dashboard: empty or duplicate fixture name";
        Hashtbl.add names name ();
        let total, accepted, incomplete = fixture_counts fixture in
        ( consume files total,
          consume passes accepted,
          consume pending incomplete )
      in
      if
        List.fold_left deduct (total, accepted, incomplete) fixtures <> (0, 0, 0)
      then invalid_arg "Dashboard: fixture counts do not match summary"
  | Some _ -> invalid_arg "Dashboard: invalid fixtures"

(* The figures that the dashboard shows, read from validated inputs. *)
type figures = {
  modules : int;
  specs : int;
  tests : int;
  cases : int;
  total : int;
  accepted : int;
  incomplete : int;
  revision : string;
  old : float;
  now : float;
  pairs : int;
  date : string;
}

let figures ~verification ~compatibility ~serial =
  if integer verification "schema" <> 1 || integer compatibility "schema" <> 1
  then invalid_arg "Dashboard: unsupported schema";
  let modules = integer verification "modules" in
  let specs = integer verification "specifications" in
  let tests = integer verification "tested_modules" in
  if modules = 0 || specs > modules || tests > modules then
    invalid_arg "Dashboard: inconsistent module coverage";
  let cases = integer verification "native_cases" in
  let summary = field compatibility "summary" in
  let total = integer summary "total"
  and accepted = integer summary "accepted"
  and incomplete = integer summary "incomplete" in
  if total = 0 || accepted > total || incomplete > total - accepted then
    invalid_arg "Dashboard: inconsistent compatibility coverage";
  reconcile_fixtures compatibility ~total ~accepted ~incomplete;
  if field compatibility "working_tree" <> Json.bool false then
    invalid_arg "Dashboard: expected a clean compatibility snapshot";
  let revision = string compatibility "compiler_revision" in
  if String.length revision < 7 then
    invalid_arg "Dashboard: missing compatibility revision";
  let old, now, pairs = serial_comparison serial in
  let date = string verification "date" in
  {
    modules;
    specs;
    tests;
    cases;
    total;
    accepted;
    incomplete;
    revision;
    old;
    now;
    pairs;
    date;
  }

let svg
    {
      modules;
      specs;
      tests;
      cases;
      total;
      accepted;
      incomplete;
      revision;
      old;
      now;
      pairs;
      date;
    } =
  let buffer = Buffer.create 8192 in
  let add format = Printf.bprintf buffer format in
  let text ?(class_ = "") x y size content =
    add "<text class=\"%s\" x=\"%d\" y=\"%d\" font-size=\"%d\">%s</text>\n"
      class_ x y size (escape content)
  in
  add
    "<svg xmlns=\"http://www.w3.org/2000/svg\" width=\"960\" height=\"336\" \
     viewBox=\"0 0 960 336\" role=\"img\" aria-labelledby=\"title \
     description\">\n";
  add "<title id=\"title\">agx measured progress</title>\n";
  add
    "<desc id=\"description\">Colocated safe specification models, named \
     behavior tests, pinned compatibility corpus module acceptance and \
     incomplete checks, and median wall time for serial checking of 32 roots \
     importing Data.Nat.Properties. Coverage indicators count modules and \
     cases. Native implementation refinement: open.</desc>\n";
  add
    "<style>\n\
     svg{font-family:Archivo,Arial,sans-serif;color:#28231f}\n\
     text{fill:currentColor}.muted{fill:#5b5149}.number{font-weight:600;letter-spacing:-1px}\n\
     .header{fill:#dcdbd3}.date{text-anchor:end}.rule{fill:none;stroke:#b7ad9e}\n\
     .before{fill:#9d8e7f}.after,.accent{fill:#7c252b}\n\
     </style>\n";
  add
    "<rect width=\"960\" height=\"336\" fill=\"#e8e6de\"/>\n\
     <rect width=\"960\" height=\"63\" fill=\"#7c252b\"/>\n\
     <path class=\"rule\" d=\"M28 174H932 M28 295H932 M326 86V154 M644 \
     86V154\"/>\n";
  text ~class_:"header number" 28 41 26 "Measured progress";
  text ~class_:"header date" 932 39 15
    ("Verification · " ^ String.sub date 0 (min 10 (String.length date)));
  text ~class_:"number" 28 116 34 (count specs ^ " / " ^ count modules);
  text ~class_:"muted" 28 142 15 "modules with safe specifications";
  text ~class_:"number" 350 116 34 (count cases);
  text ~class_:"muted" 350 142 15 "named behavior tests";
  text ~class_:"number" 672 116 34 (count accepted ^ " / " ^ count total);
  text ~class_:"muted" 672 142 15
    ("pinned modules accepted · " ^ String.sub revision 0 7);
  text ~class_:"muted" 672 162 14 (count incomplete ^ " incomplete");
  let largest = max old now in
  text 28 212 19 "Serial checking";
  text ~class_:"muted" 28 237 14 "32 roots importing Data.Nat.Properties";
  text ~class_:"muted" 28 258 14
    (Printf.sprintf "Median wall time · %d paired runs" pairs);
  add
    "<rect class=\"before\" x=\"350\" y=\"208\" width=\"%.2f\" height=\"8\"/>\n\
     <rect class=\"after\" x=\"350\" y=\"239\" width=\"%.2f\" height=\"8\"/>\n"
    (old /. largest *. 320.)
    (now /. largest *. 320.);
  text ~class_:"muted" 690 217 15 ("Before · " ^ seconds old);
  text ~class_:"accent" 690 248 15 ("Shared · " ^ seconds now);
  text ~class_:"number accent" 854 242 34 (Printf.sprintf "%.1f×" (old /. now));
  text ~class_:"muted" 28 318 14
    (count tests ^ " / " ^ count modules
   ^ " modules have tests · Native refinement remains open");
  add "</svg>\n";
  Buffer.contents buffer

let render ~verification ~compatibility ~serial =
  svg (figures ~verification ~compatibility ~serial)
