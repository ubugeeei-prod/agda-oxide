module BlockNames = Block_names

(* Whether the pragma token [token] begins with the word POLARITY, read in
   place: every block looks for these pragmas, and most have none. *)
let names_polarity e token =
  let pragma = Lex.token e.Session.tokens token in
  let source = Lex.source e.tokens in
  let stop = pragma.#start + pragma.#length in
  let rec first index =
    if index < stop then
      match Source.byte source index with
      | ' ' | '\t' | '\n' | '\r' -> first (index + 1)
      | _ -> index
    else index
  in
  let word = "POLARITY" in
  let at = first (pragma.#start + 3) in
  let rec same offset =
    offset = String.length word
    || (Source.byte source (at + offset) = word.[offset] && same (offset + 1))
  in
  at + String.length word < stop && same 0

(* The POLARITY pragmas of a block, as Agda's [fixitiesAndPolarities']
   collects them: looking into mutual, abstract, private, instance, macro,
   and opaque blocks. Each is its token, the name, and the written
   polarities. *)
let rec pragmas e (declarations : Parse.declaration list) =
  List.concat_map
    (fun (declaration : Parse.declaration) ->
      match declaration.decl with
      | Pragma when not (names_polarity e declaration.token) -> []
      | Pragma -> (
          match BlockNames.pragma_words e declaration.token with
          | [ "POLARITY" ] ->
              Session.fail e declaration.token "a POLARITY pragma needs a name"
          | "POLARITY" :: name :: words -> [ (declaration.token, name, words) ]
          | _ -> [])
      | Block
          ( ( Mutual | Interleaved | Abstract | Private | Instance_block | Macro
            | Opaque ),
            inner ) ->
          pragmas e inner
      | _ -> [])
    declarations

(* Agda's [parsePolarity]; an unknown word was reported and reads as [*]. *)
let occurrence_of_word = function
  | "_" -> Session.Unused
  | "++" -> Session.Strict_pos
  | "+" -> Session.Just_pos
  | "-" -> Session.Just_neg
  | _ -> Session.Mixed

(* What the POLARITY pragmas of a block declare, Agda's [Polarities]: the
   occurrences given for each name the block declares. A pragma without
   polarities declares nothing. *)
let polarities e declarations =
  match pragmas e declarations with
  | [] -> Session.Names.of_list []
  | pragmas ->
      let declared = BlockNames.declared e declarations in
      List.fold_left
        (fun polarities (_, name, words) ->
          if words = [] || not (List.mem name declared) then polarities
          else
            Session.Names.add name
              (List.map occurrence_of_word words)
              polarities)
        (Session.Names.of_list []) pragmas

let check_words e (token, _, words) =
  if words = [] then
    Session.warn e token EmptyPolarityPragma
      "POLARITY pragma without polarities (ignored)."
  else
    List.iter
      (function
        | "_" | "++" | "+" | "-" | "*" -> ()
        | word ->
            Session.warn e token UnknownPolarity
              ("Replacing unknown polarity " ^ word ^ " by *"))
      words

let rec reject_repeats e seen = function
  | [] -> ()
  | (token, name, _) :: rest ->
      if List.mem name seen then
        Session.fail e token ("Multiple polarity pragmas for " ^ name);
      reject_repeats e (name :: seen) rest

(* One warning, at the first of the pragmas, that lists their names. *)
let warn_names e warning message = function
  | [] -> ()
  | (token, _, _) :: _ as pragmas ->
      let names = List.map (fun (_, name, _) -> name) pragmas in
      Session.warn e token warning
        (message ^ " "
        ^ String.concat ", " (List.sort_uniq String.compare names))

(* Agda's checks of the POLARITY pragmas of a block: at most one for each
   name, and each for a postulate the block declares. *)
let check e declarations =
  match pragmas e declarations with
  | [] -> ()
  | pragmas ->
      List.iter (check_words e) pragmas;
      let given = List.filter (fun (_, _, words) -> words <> []) pragmas in
      reject_repeats e [] given;
      let among names (_, name, _) = List.mem name names in
      let known, unknown =
        List.partition (among (BlockNames.declared e declarations)) given
      in
      warn_names e UnknownNamesInPolarityPragmas
        "The following names are not declared in the same scope as their \
         polarity pragmas (they could for instance be out of scope, imported \
         from another module, or declared in a super module):"
        unknown;
      let postulated = BlockNames.postulated e declarations in
      warn_names e PolarityPragmasButNotPostulates
        "Polarity pragmas have been given for the following identifiers which \
         are not postulates:"
        (List.filter (fun pragma -> not (among postulated pragma)) known)
