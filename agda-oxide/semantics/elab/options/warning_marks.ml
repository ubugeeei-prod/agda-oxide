(* The syntactic marks around which Agda can raise a warning that agx does not
   decide. *)

let attribute = "@"
let dot = "."
let dot_in_with = ". with"
let absurd = "()"
let lone_constructors = "data _"
let pragma name = "{-# " ^ name

(* The words of a pragma after its opening delimiter. *)
let pragma_words text =
  let blank = function '\n' | '\r' | '\t' -> ' ' | c -> c in
  let length = String.length text in
  if length < 3 then []
  else
    String.sub text 3 (length - 3)
    |> String.map blank |> String.split_on_char ' '
    |> List.filter (fun word -> word <> "")

(* Whether the pragma at a checked position raises no warning. *)
let is_checked_pragma = function
  | [ ("NON_TERMINATING" | "NO_TERMINATION_CHECK"); "#-}" ] -> true
  | "COMPILE" :: "GHC" :: _ :: "=" :: code :: _ ->
      code <> "type" && code <> "data" && code <> "#-}"
  | _ -> false

let is_known_builtin = function
  | "BUILTIN" :: name :: _ -> not (Warnings.builtin_declares_identifier name)
  | _ -> false

(* What the bars before with-patterns tell about the dots of a file. *)
type bars = Absent | All_checked | Some_unchecked

type scan = {
  tokens : Lex.t;
  checked : Checked_marks.t;
  mutable found : (string * int) list;
  mutable directive_list : int;
      (** the parenthesis that opens the latest directive's list *)
  mutable bars : bars;
}

(* Keep the first token that has each mark. *)
let add scan mark token =
  if not (List.mem_assoc mark scan.found) then
    scan.found <- (mark, token) :: scan.found

let is_checked scan token = Checked_marks.is_checked scan.checked token

let rec significant scan index =
  if index < Lex.count scan.tokens && Lex.is_trivia (Lex.kind scan.tokens index)
  then significant scan (index + 1)
  else index

let next scan index = significant scan (index + 1)

(* A keyword is a mark by its own text. Tie each renaming list to its first
   source name. A later, unrelated directive must still be able to trigger a
   refusal. *)
let is_checked_word scan index = function
  | "public" | "constructor" | "eta-equality" | "no-eta-equality" | "inductive"
  | "pattern" | "macro" ->
      is_checked scan index
  | "renaming" ->
      let left = next scan index in
      Lex.kind scan.tokens left = Left_paren && is_checked scan (next scan left)
  | _ -> false

let word scan index =
  let text = Lex.text scan.tokens index in
  if not (is_checked_word scan index text) then add scan text index;
  match text with
  | "using" | "hiding" | "renaming" ->
      (* Empty directive lists are not absurd patterns. *)
      scan.directive_list <- next scan index
  | "data" when Lex.kind scan.tokens (next scan index) = Underscore ->
      add scan lone_constructors index
  | _ -> ()

let pragma_mark scan index =
  match pragma_words (Lex.text scan.tokens index) with
  | [] -> ()
  | name :: _ as words ->
      let is_decided =
        is_known_builtin words
        || (is_checked_pragma words && is_checked scan index)
      in
      if not is_decided then add scan (pragma name) index

(* A dot inside a qualified name follows a name directly. *)
let is_qualifying_dot scan index =
  index > 0 && Lex.kind scan.tokens (index - 1) = Name

let token scan index =
  match Lex.kind scan.tokens index with
  | Keyword | Name -> word scan index
  | Pragma -> pragma_mark scan index
  | Bar when scan.bars <> Some_unchecked ->
      scan.bars <-
        (if is_checked scan index then All_checked else Some_unchecked)
  | At when not (is_checked scan index) -> add scan attribute index
  | Dot when not (is_checked scan index || is_qualifying_dot scan index) ->
      add scan dot index
  | Left_paren
    when index <> scan.directive_list
         && (not (is_checked scan index))
         && Lex.kind scan.tokens (next scan index) = Right_paren ->
      add scan absurd index
  | _ -> ()

(* A dot can be a projection that the clauses of a with-function write
   differently. *)
let add_dot_in_with scan =
  let has mark = List.mem_assoc mark scan.found in
  match List.assoc_opt dot scan.found with
  | Some token when (scan.bars <> All_checked && has "with") || has "rewrite" ->
      add scan dot_in_with token
  | _ -> ()

(* Each mark the source contains, with the first token that has it. *)
let find tokens checked =
  let scan =
    { tokens; checked; found = []; directive_list = -1; bars = Absent }
  in
  for index = 0 to Lex.count tokens - 1 do
    token scan index
  done;
  add_dot_in_with scan;
  scan.found
