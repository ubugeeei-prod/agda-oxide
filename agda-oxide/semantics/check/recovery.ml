(* Error recovery for editor checks.

   Checking stops at the first error, as Agda's does. An editor still wants
   the errors after it and the names it resolves. When an editor check
   fails inside a declaration of the checked source, the failed declaration
   is blanked out and the source is checked again. Blanking replaces every byte
   except line breaks by a space, so positions, layout, and lines are those
   of the original source. Each further check is an ordinary check of a
   source without the failed declarations: nothing it reports is a fact
   about the original, and the original's result stays its first error.

   Recovery removes as little as it can. A failed clause goes alone, so
   the other clauses of its function are still checked; a failed signature
   goes with its clauses; a declaration inside a module, a mutual block, a
   datatype, a record, or a [where] block goes without its enclosing
   declaration. What that leaves can fail in turn without a new cause: a
   signature whose clauses are gone, clauses that no longer cover, or a
   use of a removed name. Such an error is not reported: its function, or
   the declaration using the name, is removed in turn. Recovery stops at the error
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

type shape = Signature | Clause | Other

(* A declaration's bytes: from its first token to the next declaration of its
   block, or to the end of the declaration or source that holds it. *)
type extent = {
  first : int;
  stop : int;
  names : string list;
  recoverable : bool;
      (* Not an import or an opening: without their names nothing after
         them could be told apart from noise. *)
  shape : shape;
  depth : int;  (** 0 for a top-level declaration, one more per block. *)
  parent : int;  (** The enclosing declaration's [first], or -1. *)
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

(* The declarations of a block, in source order, that a declaration holds:
   a module's body, a mutual, private, or other block, a datatype's
   constructors, a record's body, and a clause's [where] block. *)
let nested (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Module { body; _ } | Parse.Block (_, body) -> body
  | Parse.Data { constructors = Some body; _ }
  | Parse.Record { body = Some body; _ } ->
      body
  | Parse.Clause { where_ = Some (Parse.Local_where body); _ }
  | Parse.Clause { where_ = Some (Parse.Named_where { body; _ }); _ } ->
      body
  | _ -> []

(* What a declaration means for recovery: its shape, and whether the rest of
   the source can be checked without it. *)
let classify (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Signature _ -> (Signature, true)
  | Parse.Clause _ -> (Clause, true)
  | Parse.Import _ | Parse.Open _ -> (Other, false)
  | _ -> (Other, true)

(* Every declaration of the source, nested ones included, each up to the
   next declaration of its block or the end of the declaration holding it. *)
let extents syntax =
  let tokens = Parse.tokens syntax in
  let start (declaration : Parse.declaration) =
    (Lex.token tokens declaration.token).#start
  in
  let rec block ~depth ~parent ~limit declarations =
    let signed =
      List.concat_map
        (fun (declaration : Parse.declaration) ->
          match declaration.decl with
          | Parse.Signature _ -> declared tokens declaration
          | _ -> [])
        declarations
    in
    (* Clauses that follow a signature define its names, also when they are
       written with an operator and start with an operand. [group] holds
       the names of the signature that the preceding run of clauses
       follows. *)
    let rec build group = function
      | [] -> []
      | (declaration : Parse.declaration) :: rest ->
          let first = start declaration in
          let stop = match rest with next :: _ -> start next | [] -> limit in
          let own =
            List.filter
              (fun name -> List.mem name signed)
              (declared tokens declaration)
          in
          let names, group =
            match declaration.decl with
            | Parse.Signature _ -> (own, own)
            | Parse.Clause _ ->
                let followed =
                  List.filter (fun name -> not (List.mem name own)) group
                in
                (own @ followed, group)
            | Parse.Pragma -> (own, group)
            | _ -> (own, [])
          in
          let shape, recoverable = classify declaration in
          { first; stop; names; recoverable; shape; depth; parent }
          :: block ~depth:(depth + 1) ~parent:first ~limit:stop
               (nested declaration)
          @ build group rest
    in
    build [] declarations
  in
  block ~depth:0 ~parent:(-1)
    ~limit:(Source.length (Lex.source tokens))
    (Parse.declarations syntax)

type scope = Alone | Group

(* The declarations to blank for an error at [offset]: the innermost one
   containing it, alone if it is a clause and [scope] allows, else with the
   declarations of its block that declare or define one of its names. *)
let failed ?(scope = Alone) extents offset =
  let innermost found extent =
    match found with
    | _ when not (extent.first <= offset && offset < extent.stop) -> found
    | Some deepest when deepest.depth >= extent.depth -> found
    | _ -> Some extent
  in
  match List.fold_left innermost None extents with
  | None -> None
  | Some containing when not containing.recoverable -> None
  | Some containing when scope = Alone && containing.shape = Clause ->
      Some ([ containing ], containing.names)
  | Some containing ->
      let shares extent =
        extent == containing
        || extent.parent = containing.parent
           && List.exists
                (fun name -> List.mem name containing.names)
                extent.names
      in
      Some (List.filter shares extents, containing.names)

(* Blanking keeps every line break and replaces every other byte of the
   failed declarations by a space. When that changes how the rest parses,
   as when a later [module M where] becomes the first declaration of a file
   without a header and so its header, an empty [private] block at the first
   blanked declaration keeps the declarations in place. *)
let placeholder = "private"

(* Write the placeholder at the first of the blanked extents, if it fits. *)
let hold_place bytes extents =
  match
    List.sort (fun left right -> Int.compare left.first right.first) extents
  with
  | [] -> false
  | { first; stop; _ } :: _ ->
      let size = String.length placeholder in
      let fits = ref (first + size <= stop) in
      for index = first to first + size - 1 do
        if !fits && Bytes.get bytes index <> ' ' then fits := false
      done;
      if !fits then Bytes.blit_string placeholder 0 bytes first size;
      !fits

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
  if (not hold) || hold_place bytes extents then
    Some (Source.of_string (Bytes.to_string bytes))
  else None

(* The source without the blanked declarations, parsed again: with the
   placeholder only when it does not parse without. *)
let reparse ~path source blanked =
  let attempt hold =
    Option.bind (blank ~hold source blanked) (fun text ->
        Result.to_option (Result.bind (Check.scan ~path text) Check.parse))
  in
  match attempt false with Some _ as retried -> retried | None -> attempt true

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

(* What blanking part of a function leaves: a signature whose clauses are
   gone, or clauses that no longer cover. The whole function goes next. *)
let consequences = [ "missing definition of "; "incomplete pattern matching" ]

let consequence (error : Check.diagnostic) =
  List.exists
    (fun prefix -> String.starts_with ~prefix error.message)
    consequences

let in_source (error : Check.diagnostic) =
  error.kind = Check.Typing && Option.is_none error.file

let by_position (left : Check.diagnostic) (right : Check.diagnostic) =
  Int.compare left.start right.start

(* What the checks so far found, latest first, and what further checks may
   still use. *)
type progress = {
  errors : Check.diagnostic list;
  navigations : Check.navigation list;
  blanked : extent list;
  names : string list;  (** What the blanked declarations declared. *)
  budget : int;  (** Steps. *)
  runs : int;  (** Checks, including those that report nothing new. *)
}

let spent ~limit navigation =
  match Check.navigation_remaining_steps navigation with
  | Some remaining -> max 1 (limit - remaining)
  | None -> limit

(* Run a check, and return with its result the occurrences it recorded. *)
let navigated run =
  let latest = ref (Check.no_navigation ()) in
  let result = run ~navigate:(fun found -> latest := found) in
  (result, !latest)

let is_blanked progress (error : Check.diagnostic) =
  List.exists
    (fun { first; stop; _ } -> first <= error.start && error.start < stop)
    progress.blanked

(* Blank the declarations that [error] fails, too. [scope] says how much it
   removes. *)
let remove extents ~scope progress (error : Check.diagnostic) =
  failed ~scope extents error.start
  |> Option.map (fun (failing, names) ->
         {
           progress with
           blanked = failing @ progress.blanked;
           names = names @ progress.names;
         })

(* Check the source again without the blanked declarations. *)
let recheck ~path ~run source progress =
  reparse ~path source progress.blanked
  |> Option.map (fun retried ->
         let limit = progress.budget in
         let outcome, navigation =
           navigated (fun ~navigate ->
               run ?max_steps:(Some limit) ~navigate retried)
         in
         ( {
             progress with
             navigations = navigation :: progress.navigations;
             budget = limit - spent ~limit navigation;
             runs = progress.runs - 1;
           },
           outcome ))

let check ?(max_errors = default_max_errors) ~max_steps ~path ~run syntax =
  let source = Lex.source (Parse.tokens syntax) in
  let result, first =
    navigated (fun ~navigate -> run ?max_steps:None ~navigate syntax)
  in
  let rec recover extents ~scope progress error =
    let ( let* ) = Option.bind in
    let finished =
      List.length progress.errors >= max_errors
      || progress.budget <= 0 || progress.runs <= 0
    in
    let rechecked =
      if finished then None
      else
        let* removed = remove extents ~scope progress error in
        recheck ~path ~run source removed
    in
    match rechecked with
    | None -> progress
    | Some (progress, Error next)
      when in_source next && not (is_blanked progress next) ->
        if depends progress.names next then
          recover extents ~scope:Alone progress next
        else if consequence next then recover extents ~scope:Group progress next
        else
          let errors = next :: progress.errors in
          recover extents ~scope:Alone { progress with errors } next
    | Some (progress, (Ok _ | Error _)) -> progress
  in
  match result with
  | Ok _ -> { result; errors = []; navigation = first }
  | Error error when not (in_source error) ->
      { result; errors = [ error ]; navigation = first }
  | Error error ->
      let { errors; navigations; _ } =
        recover (extents syntax) ~scope:Alone
          {
            errors = [ error ];
            navigations = [ first ];
            blanked = [];
            names = [];
            budget = max_steps;
            runs = 4 * max_errors;
          }
          error
      in
      {
        result;
        errors = List.stable_sort by_position (List.rev errors);
        navigation =
          (match navigations with
          | latest :: earlier -> Check.after ~earlier:(List.rev earlier) latest
          | [] -> first);
      }
