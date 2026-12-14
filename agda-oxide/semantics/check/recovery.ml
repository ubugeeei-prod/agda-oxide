(* Error recovery for editor checks.

   Checking stops at the first error, as Agda's does. An editor still wants
   the errors after it and the names it resolves. When an editor check
   fails inside a top-level declaration of the checked source, that
   declaration, with the other declarations of the names it declares, is
   blanked out and the source is checked again. Blanking replaces every byte
   except line breaks by a space, so positions, layout, and lines are those
   of the original source. Each further check is an ordinary check of a
   source without the failed declarations: nothing it reports is a fact
   about the original, and the original's result stays its first error.

   A later error that only says a blanked name is not in scope means its
   declaration depends on a failed one: it is blanked in turn without a
   diagnostic of its own, as an error the editor already shows explains it. Recovery stops at the error
   budget, when the step budget of the further checks is spent, at an error
   outside a top-level declaration of the source or in another file, and
   when a check succeeds. *)

type outcome = {
  result : (Check.t, Check.diagnostic) result;
      (** The first check's result: the module checks only if it does. *)
  errors : Check.diagnostic list;
      (** Every error found, sorted by position; the first check's error comes
          first among errors at one position. *)
  navigation : Check.navigation;
      (** The occurrences of every check, the latest winning. *)
}

let default_max_errors = 16

(* A top-level declaration's bytes: from its first token to the next
   declaration's, or to the end of the source. *)
type extent = {
  first : int;
  stop : int;
  names : string list;
  recoverable : bool;
      (* Not an import or an opening: without their names nothing after
         them could be told apart from noise. *)
}

let significant tokens token =
  let count = Lex.count tokens in
  let rec next token =
    if token >= count then None
    else if Lex.is_trivia (Lex.kind tokens token) then next (token + 1)
    else Some token
  in
  next token

(* What a declaration declares or defines: the names of a signature, and
   the first name of a clause, which is the defined name unless the clause
   is written with an operator. *)
let declared tokens (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Signature { names; _ } -> List.map (Lex.text tokens) names
  | Parse.Clause _ -> (
      match significant tokens declaration.token with
      | Some token when Lex.kind tokens token = Lex.Name ->
          [ Lex.text tokens token ]
      | Some _ | None -> [])
  | _ -> []

let extents syntax =
  let tokens = Parse.tokens syntax in
  let length = Source.length (Lex.source tokens) in
  let declarations = Parse.declarations syntax in
  let signed =
    List.concat_map
      (fun (declaration : Parse.declaration) ->
        match declaration.decl with
        | Parse.Signature _ -> declared tokens declaration
        | _ -> [])
      declarations
  in
  let start (declaration : Parse.declaration) =
    (Lex.token tokens declaration.token).#start
  in
  (* Clauses that follow a signature define its names, also when they are
     written with an operator and start with an operand. [group] holds the
     names of the signature that the preceding run of clauses follows. *)
  let rec build group = function
    | [] -> []
    | (declaration : Parse.declaration) :: rest ->
        let stop = match rest with next :: _ -> start next | [] -> length in
        let own =
          List.filter
            (fun name -> List.mem name signed)
            (declared tokens declaration)
        in
        let group =
          match declaration.decl with
          | Parse.Signature _ -> own
          | Parse.Clause _ | Parse.Pragma -> group
          | _ -> []
        in
        let names =
          match declaration.decl with
          | Parse.Clause _ ->
              own @ List.filter (fun name -> not (List.mem name own)) group
          | _ -> own
        in
        let recoverable =
          match declaration.decl with
          | Parse.Import _ | Parse.Open _ -> false
          | _ -> true
        in
        { first = start declaration; stop; names; recoverable }
        :: build group rest
  in
  build [] declarations

(* The declarations to blank for an error at [offset]: the one containing
   it, and those declaring or defining one of its names. *)
let failed extents offset =
  match
    List.find_opt
      (fun extent -> extent.first <= offset && offset < extent.stop)
      extents
  with
  | None -> None
  | Some containing when not containing.recoverable -> None
  | Some containing ->
      let shares extent =
        extent == containing
        || List.exists (fun name -> List.mem name containing.names) extent.names
      in
      Some (List.filter shares extents, containing.names)

(* Blanking keeps every line break and replaces every other byte of the
   failed declarations by a space. When that changes how the rest parses,
   as when a later [module M where] becomes the first declaration of a file
   without a header and so its header, an empty [private] block at the first
   blanked declaration keeps the declarations in place. *)
let placeholder = "private"

let blank ?(hold = false) source extents =
  let bytes = Bytes.of_string (Source.bytes source) in
  List.iter
    (fun extent ->
      for index = extent.first to extent.stop - 1 do
        match Bytes.get bytes index with
        | '\n' | '\r' -> ()
        | _ -> Bytes.set bytes index ' '
      done)
    extents;
  let held =
    if not hold then true
    else
      match
        List.sort (fun left right -> Int.compare left.first right.first) extents
      with
      | [] -> false
      | first :: _ ->
          let size = String.length placeholder in
          let fits = ref (first.first + size <= first.stop) in
          for index = first.first to first.first + size - 1 do
            if !fits && Bytes.get bytes index <> ' ' then fits := false
          done;
          if !fits then Bytes.blit_string placeholder 0 bytes first.first size;
          !fits
  in
  if held then Some (Source.of_string (Bytes.to_string bytes)) else None

(* A blanked name is not in scope in a later check. *)
let not_in_scope = "not in scope: "

let depends names (error : Check.diagnostic) =
  let prefix = String.length not_in_scope in
  String.length error.message > prefix
  && String.sub error.message 0 prefix = not_in_scope
  &&
  let name =
    String.sub error.message prefix (String.length error.message - prefix)
  in
  let last =
    match String.rindex_opt name '.' with
    | Some dot when dot + 1 < String.length name ->
        String.sub name (dot + 1) (String.length name - dot - 1)
    | _ -> name
  in
  List.mem last names

let in_source (error : Check.diagnostic) =
  error.kind = Check.Typing && Option.is_none error.file

let by_position (left : Check.diagnostic) (right : Check.diagnostic) =
  Int.compare left.start right.start

let check ?(max_errors = default_max_errors) ~max_steps ~path ~run syntax =
  let first = ref (Check.no_navigation ()) in
  let result =
    run ?max_steps:None ~navigate:(fun found -> first := found) syntax
  in
  match result with
  | Ok _ -> { result; errors = []; navigation = !first }
  | Error error when not (in_source error) ->
      { result; errors = [ error ]; navigation = !first }
  | Error error ->
      let source = Lex.source (Parse.tokens syntax) in
      let extents = extents syntax in
      let finish errors navigations =
        {
          result;
          errors = List.stable_sort by_position (List.rev errors);
          navigation =
            (match navigations with
            | latest :: earlier ->
                Check.after ~earlier:(List.rev earlier) latest
            | [] -> !first);
        }
      in
      let spent ~limit navigation =
        match Check.navigation_remaining_steps navigation with
        | Some remaining -> max 1 (limit - remaining)
        | None -> limit
      in
      (* [budget] counts the steps the further checks may still take. *)
      let rec recover (error : Check.diagnostic) navigations errors blanked
          names budget =
        if List.length errors >= max_errors || budget <= 0 then
          finish errors navigations
        else
          match failed extents error.start with
          | None -> finish errors navigations
          | Some (failing, failed_names) -> (
              let blanked = failing @ blanked in
              let names = failed_names @ names in
              let reparse hold =
                match blank ~hold source blanked with
                | None -> None
                | Some text -> (
                    match Result.bind (Check.scan ~path text) Check.parse with
                    | Ok retried -> Some retried
                    | Error _ -> None)
              in
              match
                match reparse false with
                | Some retried -> Ok retried
                | None -> Option.to_result ~none:() (reparse true)
              with
              | Error _ -> finish errors navigations
              | Ok retried -> (
                  let latest = ref (Check.no_navigation ()) in
                  let outcome =
                    run ?max_steps:(Some budget)
                      ~navigate:(fun found -> latest := found)
                      retried
                  in
                  let navigations = !latest :: navigations in
                  let budget = budget - spent ~limit:budget !latest in
                  match outcome with
                  | Error next when in_source next ->
                      let inside extent =
                        extent.first <= next.start && next.start < extent.stop
                      in
                      if List.exists inside blanked then
                        finish errors navigations
                      else if depends names next then
                        recover next navigations errors blanked names budget
                      else
                        recover next navigations (next :: errors) blanked names
                          budget
                  | Ok _ | Error _ -> finish errors navigations))
      in
      recover error [ !first ] [ error ] [] [] max_steps
