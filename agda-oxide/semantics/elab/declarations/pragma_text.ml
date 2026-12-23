(* The text of a pragma. Most pragmas are lists of words; the others are
   scanned for names and string literals. *)

let body e token =
  let text = Session.text e token in
  if String.length text < 6 || not (String.ends_with ~suffix:"#-}" text) then
    Session.fail e token "malformed pragma";
  String.sub text 3 (String.length text - 6)

let words body =
  body
  |> String.map (function '\n' | '\r' | '\t' -> ' ' | c -> c)
  |> String.split_on_char ' '
  |> List.filter (fun word -> word <> "")

let scan body = Lex.scan (Source.of_string body)

(* The first token from [index] that is not trivia. *)
let rec significant tokens index =
  if Lex.is_trivia (Lex.kind tokens index) then significant tokens (index + 1)
  else index

let after tokens index = significant tokens (index + 1)

(* The token that follows the pragma's keyword. *)
let first_argument tokens = after tokens (significant tokens 0)

type name = { path : string list; base : string }

let spelling { path; base } = String.concat "." (path @ [ base ])

(* The qualified name after the keyword, and the token that follows it. *)
let name_argument e token kind tokens =
  let rec read path index =
    if Lex.kind tokens index <> Lex.Name then
      Session.fail e token (kind ^ " expects a name");
    let component = Lex.text tokens index in
    let next = after tokens index in
    if Lex.kind tokens next = Lex.Dot then
      read (component :: path) (after tokens next)
    else ({ path = List.rev path; base = component }, next)
  in
  read [] (first_argument tokens)

(* The string literal at [index], which ends the pragma. *)
let message_argument e token kind tokens index =
  if
    Lex.has_errors tokens
    || Lex.kind tokens index <> Lex.String
    || Lex.kind tokens (after tokens index) <> Lex.End
  then Session.fail e token (kind ^ " expects one string literal");
  match Lex.literal tokens index with
  | Ok (Lex.Text message) -> message
  | Ok (Lex.Scalar _) -> Session.fail e token (kind ^ " expects a string")
  | Error message -> Session.fail e token (kind ^ ": " ^ message)

let not_in_scope e token name =
  Session.warn e token NotInScope ("Not in scope: " ^ name)
