exception Failed of string

type region = { id : int; start : int; stop : int }
type file = { path : string; text : string; regions : region list }
type location = { file : string; line : int; column : int }

let fail message = raise (Failed message)

let read_file, write_file, make_directories =
  Exec.(read_file, write_file, make_directories)

let non_empty_lines text =
  String.split_on_char '\n' text |> List.filter (fun line -> line <> "")

let git arguments =
  match Exec.run ~timeout:120. ("git" :: arguments) with
  | { status = Exited 0; stdout; _ } -> stdout
  | { stderr; _ } -> fail ("git " ^ String.concat " " arguments ^ ": " ^ stderr)

(* Wrappers bind operands to names, which an allocation check may reject;
   the mirror builds without it. *)
let without_allocation_check text =
  let marker = "-zero-alloc-check all"
  and replacement = "-zero-alloc-check none" in
  let length = String.length marker in
  let output = Buffer.create (String.length text) in
  let rec go index =
    if index >= String.length text then ()
    else if
      index + length <= String.length text
      && String.equal (String.sub text index length) marker
    then (
      Buffer.add_string output replacement;
      go (index + length))
    else (
      Buffer.add_char output text.[index];
      go (index + 1))
  in
  go 0;
  Buffer.contents output

(* Functions marked [@zero_alloc] are checked even without the flag, so the
   whole workspace turns the check off. *)
let unchecked_allocation =
  "\n(env\n (_\n  (ocamlopt_flags\n   (:standard -zero-alloc-check none))))\n"

let place ~root path text =
  let target = Filename.concat root path in
  if not (Sys.file_exists target && String.equal (read_file target) text) then (
    make_directories (Filename.dirname target);
    write_file target text)

(* The copy is not a repository: Dune reads none of the files that describe
   one, and a stray [.gitmodules] would name submodules that are only links. *)
let git_metadata path =
  String.starts_with ~prefix:".git" (Filename.basename path)

let submodules () =
  git [ "ls-files"; "--stage" ]
  |> non_empty_lines
  |> List.filter_map (fun line ->
         if String.starts_with ~prefix:"160000 " line then
           match String.index_opt line '\t' with
           | Some tab ->
               Some (String.sub line (tab + 1) (String.length line - tab - 1))
           | None -> None
         else None)

let sources () =
  let submodules = submodules () in
  git [ "ls-files"; "--cached"; "--others"; "--exclude-standard" ]
  |> non_empty_lines
  |> List.filter (fun path ->
         (not (List.mem path submodules))
         && (not (String.starts_with ~prefix:"_build" path))
         && (not (git_metadata path))
         && Sys.file_exists path
         && not (Sys.is_directory path))

let synchronize ~root =
  List.iter
    (fun path ->
      let text = read_file path in
      place ~root path
        (if String.equal path "dune-workspace" then text ^ unchecked_allocation
         else if
           String.equal (Filename.basename path) "dune"
           || Filename.check_suffix path ".dune"
         then without_allocation_check text
         else text))
    (sources ());
  List.iter
    (fun path ->
      let target = Filename.concat root path in
      match Unix.lstat target with
      | _ -> ()
      | exception Unix.Unix_error (Unix.ENOENT, _, _) ->
          make_directories (Filename.dirname target);
          Unix.symlink (Filename.concat (Sys.getcwd ()) path) target)
    (submodules ())

(* The digits after the first [marker] at or after [from], as a number. *)
let number_after text ~from marker =
  let length = String.length marker in
  let rec find index =
    if index + length > String.length text then None
    else if String.equal (String.sub text index length) marker then (
      let start = index + length in
      let stop = ref start in
      while
        !stop < String.length text
        && match text.[!stop] with '0' .. '9' -> true | _ -> false
      do
        incr stop
      done;
      int_of_string_opt (String.sub text start (!stop - start)))
    else find (index + 1)
  in
  find from

(* [File "path", line 3, characters 4-9:] or [lines 3-5, characters 4-9:]. *)
let header text =
  let prefix = "File \"" in
  if not (String.starts_with ~prefix text) then None
  else
    let after = String.length prefix in
    match String.index_from_opt text after '"' with
    | None -> None
    | Some quote -> (
        let file = String.sub text after (quote - after) in
        let number_after marker = number_after text ~from:quote marker in
        let line =
          match number_after ", line " with
          | Some line -> Some line
          | None -> number_after ", lines "
        in
        match (line, number_after "characters ") with
        | Some line, Some column -> Some { file; line; column }
        | _ -> None)

let errors output =
  let lines = String.split_on_char '\n' output in
  let rec go current found = function
    | [] -> List.rev found
    | text :: rest -> (
        match header text with
        | Some location -> go (Some location) found rest
        | None -> (
            match current with
            | Some location when String.starts_with ~prefix:"Error" text ->
                go None (location :: found) rest
            | _ -> go current found rest))
  in
  go None [] lines

(* The byte offset of a line from 1 and a byte column from 0. *)
let offset_of text ~line ~column =
  let rec offset current index =
    if current = line then Some (index + column)
    else
      match String.index_from_opt text index '\n' with
      | Some newline -> offset (current + 1) (newline + 1)
      | None -> None
  in
  offset 1 0

(* The narrowest region that contains [position]; the first of equal widths. *)
let innermost_region regions position =
  let narrower region other =
    region.stop - region.start < other.stop - other.start
  in
  List.fold_left
    (fun best region ->
      if region.start <= position && position < region.stop then
        match best with
        | Some other when not (narrower region other) -> best
        | _ -> Some region
      else best)
    None regions

(* The region that starts first after [position] on the same line. *)
let first_region_after text regions position =
  let line_end =
    Option.value
      (String.index_from_opt text position '\n')
      ~default:(String.length text)
  in
  List.fold_left
    (fun best region ->
      if position <= region.start && region.start < line_end then
        match best with
        | Some other when other.start <= region.start -> best
        | _ -> Some region
      else best)
    None regions

let region_at file ~line ~column =
  match offset_of file.text ~line ~column with
  | None -> None
  | Some position -> (
      match innermost_region file.regions position with
      | Some region -> Some region.id
      | None ->
          first_region_after file.text file.regions position
          |> Option.map (fun region -> region.id))

(* The regions of [files] that hold the errors of a build's output, by path and
   identifier. *)
let failing_regions files output =
  errors output
  |> List.filter_map (fun (location : location) ->
         match
           List.find_opt
             (fun file -> String.equal file.path location.file)
             files
         with
         | Some file ->
             region_at file ~line:location.line ~column:location.column
             |> Option.map (fun id -> (file.path, id))
         | None -> None)

let build ~root arguments render =
  let skipped = Hashtbl.create 16 in
  let skip path id = Hashtbl.mem skipped (path, id) in
  (* Every retry skips a region that was still there, so the regions of the
     first rendering bound the number of builds. *)
  let rec attempt budget =
    let files = render ~skip in
    let remaining =
      match budget with
      | Some remaining -> remaining
      | None ->
          List.fold_left
            (fun count file -> count + List.length file.regions)
            0 files
    in
    List.iter (fun file -> place ~root file.path file.text) files;
    let result =
      Exec.run ~timeout:3600.
        ([ "dune"; "build"; "--root"; root; "--profile"; "release" ] @ arguments)
    in
    match result.status with
    | Exited 0 -> ()
    | _ ->
        let output = result.stdout ^ result.stderr in
        let located = failing_regions files output in
        if located = [] || remaining = 0 then
          fail ("the mirror does not build:\n" ^ output);
        List.iter (fun region -> Hashtbl.replace skipped region ()) located;
        attempt (Some (remaining - 1))
  in
  attempt None;
  Hashtbl.fold (fun region () found -> region :: found) skipped []
  |> List.sort compare
