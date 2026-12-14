(* Build the documentation site from its Markdown sources with ag2o-docs_site
   and compare it page by page with a reference, such as the page sources
   that the site build wrote with its committed copy of the generator.

   The Agda program lib/agda/docs_site/docs_site/build.agda is compiled to
   JavaScript by ag2o and run by Node. It receives the sources and returns
   the built files in the stream format of markdown.file_map: each path and
   each content ends with NUL, with backslash and NUL escaped. This program
   reads the sources, writes the built files below the output directory, and
   reports for each built page whether its headings, link targets and text
   equal those of the reference page with the same path. *)

let usage =
  "Usage: docs_run AG2O LIBRARY CONTENT REFERENCE OUTPUT\n\
   Builds the Markdown files below CONTENT with the Agda libraries below\n\
   LIBRARY, writes the site below OUTPUT, and compares each built page with\n\
   the page at the same path below REFERENCE. The comparison is printed and\n\
   written to OUTPUT/comparison.txt."

(* ------------------------------------------------------------------ *)
(* The stream format *)

let escape_field text =
  let buffer = Buffer.create (String.length text + 16) in
  String.iter
    (function
      | '\\' -> Buffer.add_string buffer "\\\\"
      | '\000' -> Buffer.add_string buffer "\\0"
      | c -> Buffer.add_char buffer c)
    text;
  Buffer.contents buffer

let encode files =
  String.concat ""
    (List.map
       (fun (path, contents) ->
         escape_field path ^ "\000" ^ escape_field contents ^ "\000")
       files)

(* The files of a stream; a malformed stream is an error. *)
let decode text =
  let length = String.length text in
  let field start =
    let buffer = Buffer.create 256 in
    let rec go index =
      if index >= length then Error "unterminated field"
      else
        match text.[index] with
        | '\000' -> Ok (Buffer.contents buffer, index + 1)
        | '\\' when index + 1 < length && text.[index + 1] = '\\' ->
            Buffer.add_char buffer '\\';
            go (index + 2)
        | '\\' when index + 1 < length && text.[index + 1] = '0' ->
            Buffer.add_char buffer '\000';
            go (index + 2)
        | '\\' -> Error "invalid escape"
        | c ->
            Buffer.add_char buffer c;
            go (index + 1)
    in
    go start
  in
  let rec files index found =
    if index >= length then Ok (List.rev found)
    else
      match field index with
      | Error _ as error -> error
      | Ok (path, next) -> (
          match field next with
          | Error _ as error -> error
          | Ok (contents, after) -> files after ((path, contents) :: found))
  in
  files 0 []

(* ------------------------------------------------------------------ *)
(* Reading the sources and writing the site *)

let rec sources root relative =
  let directory = Filename.concat root relative in
  Sys.readdir directory |> Array.to_list |> List.sort compare
  |> List.concat_map (fun name ->
         let path = if relative = "" then name else relative ^ "/" ^ name in
         if Sys.is_directory (Filename.concat root path) then sources root path
         else [ (path, Exec.read_file (Filename.concat root path)) ])

(* A built path is relative and stays below the output directory. *)
let safe_path path =
  path <> ""
  && (not (String.starts_with ~prefix:"/" path))
  && not (List.mem ".." (String.split_on_char '/' path))

let write_site output files =
  List.iter
    (fun (path, contents) ->
      if not (safe_path path) then failwith ("unsafe built path: " ^ path);
      let target = Filename.concat output path in
      Exec.make_directories (Filename.dirname target);
      Exec.write_file target contents)
    files

(* ------------------------------------------------------------------ *)
(* Comparing pages *)

type summary = {
  title : string;
  description : string;
  elements : string list;
  headings : string list;
  links : string list;
  text : string;
}

let entities =
  [
    ("&amp;", "&");
    ("&lt;", "<");
    ("&gt;", ">");
    ("&quot;", "\"");
    ("&#39;", "'");
  ]

let decode_entities text =
  let length = String.length text in
  let buffer = Buffer.create length in
  let starts_with prefix index =
    index + String.length prefix <= length
    && String.sub text index (String.length prefix) = prefix
  in
  let rec go index =
    if index < length then
      match
        List.find_opt (fun (entity, _) -> starts_with entity index) entities
      with
      | Some (entity, value) ->
          Buffer.add_string buffer value;
          go (index + String.length entity)
      | None ->
          Buffer.add_char buffer text.[index];
          go (index + 1)
  in
  go 0;
  Buffer.contents buffer

let collapse text =
  String.split_on_char ' '
    (String.map (function '\n' | '\t' | '\r' -> ' ' | c -> c) text)
  |> List.filter (fun word -> word <> "")
  |> String.concat " "

(* The value of an attribute in the text of a tag. *)
let attribute name tag =
  let key = name ^ "=\"" in
  let n = String.length key in
  let rec find i =
    if i + n > String.length tag then None
    else if
      String.sub tag i n = key
      && (i = 0 || tag.[i - 1] = ' ' || tag.[i - 1] = '\n')
    then
      match String.index_from_opt tag (i + n) '"' with
      | Some close -> Some (String.sub tag (i + n) (close - i - n))
      | None -> None
    else find (i + 1)
  in
  find 0

let tag_name tag =
  let tag = String.lowercase_ascii tag in
  let start = if String.length tag > 0 && tag.[0] = '/' then 1 else 0 in
  let rec stop i =
    if
      i < String.length tag
      && match tag.[i] with 'a' .. 'z' | '0' .. '9' -> true | _ -> false
    then stop (i + 1)
    else i
  in
  (start = 1, String.sub tag start (stop start - start))

(* The headings, link targets and text of the body of a page. *)
let summarize html =
  let length = String.length html in
  let headings = ref [] and links = ref [] and text = Buffer.create 4096 in
  let title = Buffer.create 64
  and in_title = ref false
  and description = ref "" in
  let elements = ref [] in
  let heading = ref None in
  let in_body = ref false and skip = ref 0 in
  let rec go index =
    if index >= length then ()
    else if html.[index] = '<' then (
      let close =
        match String.index_from_opt html index '>' with
        | Some close -> close
        | None -> length - 1
      in
      let tag = String.sub html (index + 1) (max 0 (close - index - 1)) in
      let closing, name = tag_name tag in
      if !in_body && (not closing) && name <> "" && name <> "body" then
        elements := name :: !elements;
      (match (closing, name) with
      | false, "title" -> in_title := true
      | true, "title" -> in_title := false
      | false, "meta" when attribute "name" tag = Some "description" ->
          description := Option.value ~default:"" (attribute "content" tag)
      | false, "body" -> in_body := true
      | true, "body" -> in_body := false
      | false, ("script" | "style") -> incr skip
      | true, ("script" | "style") -> decr skip
      | false, ("h1" | "h2" | "h3" | "h4" | "h5" | "h6") ->
          heading := Some (Buffer.create 64)
      | true, ("h1" | "h2" | "h3" | "h4" | "h5" | "h6") -> (
          match !heading with
          | Some buffer ->
              headings :=
                collapse (decode_entities (Buffer.contents buffer)) :: !headings;
              heading := None
          | None -> ())
      | false, "a" when !in_body -> (
          match attribute "href" tag with
          | Some href -> links := decode_entities href :: !links
          | None -> ())
      | _ -> ());
      Buffer.add_char text ' ';
      go (close + 1))
    else (
      if !in_title then Buffer.add_char title html.[index];
      if !in_body && !skip = 0 then (
        Buffer.add_char text html.[index];
        Option.iter (fun b -> Buffer.add_char b html.[index]) !heading);
      go (index + 1))
  in
  go 0;
  {
    title = collapse (decode_entities (Buffer.contents title));
    description = collapse (decode_entities !description);
    elements = List.rev !elements;
    headings = List.rev !headings;
    links = List.rev !links;
    text = collapse (decode_entities (Buffer.contents text));
  }

let first_difference expected actual =
  let rec go index = function
    | e :: es, a :: as_ ->
        if e = a then go (index + 1) (es, as_)
        else Printf.sprintf "first difference at %d: %S vs %S" (index + 1) a e
    | [], a :: _ -> Printf.sprintf "extra at %d: %S" (index + 1) a
    | e :: _, [] -> Printf.sprintf "missing at %d: %S" (index + 1) e
    | [], [] -> "equal"
  in
  go 0 (expected, actual)

let compare_page ~path ~built ~reference =
  let built = summarize built and reference = summarize reference in
  let aspect name expected actual =
    if expected = actual then
      Printf.sprintf "  %s: equal (%d)\n" name (List.length actual)
    else
      Printf.sprintf "  %s: differ (%d built, %d reference); %s\n" name
        (List.length actual) (List.length expected)
        (first_difference expected actual)
  in
  let words s = String.split_on_char ' ' s in
  let equal =
    built.title = reference.title
    && built.description = reference.description
    && built.elements = reference.elements
    && built.headings = reference.headings
    && built.links = reference.links
    && built.text = reference.text
  in
  let single name expected actual =
    if expected = actual then Printf.sprintf "  %s: equal\n" name
    else Printf.sprintf "  %s: differ; %S vs %S\n" name actual expected
  in
  ( equal,
    Printf.sprintf "%s: %s\n%s%s%s%s%s%s" path
      (if equal then "equal" else "differs")
      (single "title" reference.title built.title)
      (single "description" reference.description built.description)
      (aspect "elements" reference.elements built.elements)
      (aspect "headings" reference.headings built.headings)
      (aspect "links" reference.links built.links)
      (aspect "text words" (words reference.text) (words built.text)) )

let report ~reference files =
  let pages =
    List.filter (fun (path, _) -> Filename.check_suffix path ".html") files
  in
  let results =
    List.map
      (fun (path, built) ->
        let file = Filename.concat reference path in
        if Sys.file_exists file then
          compare_page ~path ~built ~reference:(Exec.read_file file)
        else (false, path ^ ": no reference page\n"))
      pages
  in
  let equal = List.length (List.filter fst results) in
  Printf.sprintf "%d / %d pages equal\n\n%s" equal (List.length results)
    (String.concat "\n" (List.map snd results))

(* ------------------------------------------------------------------ *)
(* Building *)

let driver =
  {|import { readFileSync, writeFileSync } from "node:fs";
const [, , module, input, output] = process.argv;
const { build_encoded } = await import(module);
writeFileSync(output, build_encoded(readFileSync(input, "utf8")));
|}

let fail message =
  prerr_endline ("docs: " ^ message);
  exit 1

let build ~ag2o ~library ~content =
  Exec.with_directory (fun directory ->
      let compiled = Filename.concat directory "docs.mjs" in
      let result =
        Exec.run ~timeout:600.
          [
            ag2o;
            "build";
            "--target";
            "js";
            "--include";
            Filename.concat library "prelude";
            "--include";
            Filename.concat library "markdown";
            "--export";
            "build-encoded";
            "-o";
            compiled;
            Filename.concat library "docs_site/docs_site/build.agda";
          ]
      in
      if result.status <> Exec.Exited 0 then
        fail ("ag2o build: " ^ result.stderr);
      let input = Filename.concat directory "input" in
      let output = Filename.concat directory "output" in
      let script = Filename.concat directory "driver.mjs" in
      Exec.write_file input (encode (sources content ""));
      Exec.write_file script driver;
      let run =
        Exec.run ~timeout:600.
          [ "node"; "--stack-size=8000"; script; compiled; input; output ]
      in
      if run.status <> Exec.Exited 0 then fail ("node: " ^ run.stderr);
      match decode (Exec.read_file output) with
      | Ok files -> files
      | Error message -> fail ("malformed site stream: " ^ message))

let () =
  match Array.to_list Sys.argv with
  | [ _; ag2o; library; content; reference; output ] ->
      let files = build ~ag2o ~library ~content in
      write_site output files;
      let text = report ~reference files in
      Exec.write_file (Filename.concat output "comparison.txt") text;
      print_string text
  | _ ->
      prerr_endline usage;
      exit 2
