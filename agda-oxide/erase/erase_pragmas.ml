module Ir = Erase_ir

let trim = String.trim

(* The text before byte [at], and the text from there without the blanks
   around it. *)
let split_at text at =
  (String.sub text 0 at, trim (String.sub text at (String.length text - at)))

(* A text's first word and the rest. *)
let first_word text =
  let length = String.length text in
  let rec stop index =
    if index < length && not (String.contains " \t\r\n" text.[index]) then
      stop (index + 1)
    else index
  in
  split_at text (stop 0)

(* The keyword and the backend of a pragma, and the text after them. *)
let pragma_words text =
  let inner =
    if
      String.length text >= 6
      && String.starts_with ~prefix:"{-#" text
      && String.ends_with ~suffix:"#-}" text
    then String.sub text 3 (String.length text - 6)
    else text
  in
  let keyword, rest = first_word (trim inner) in
  let backend, rest = first_word rest in
  (keyword, backend, rest)

(* A binding from [name = code]. The name is one word, and may itself contain
   [=], as in [_>>=_]. *)
let binding ~backend ~module_name ~path text =
  let name, definition =
    match String.index_opt text ' ' with
    | Some at -> split_at text at
    | None -> (text, "")
  in
  let length = String.length definition in
  if length > 1 && definition.[0] = '=' then
    let code = trim (String.sub definition 1 (length - 1)) in
    if name = "" || code = "" then
      Error (path ^ ": empty COMPILE " ^ backend ^ " pragma")
    else Ok { Ir.agda_name = module_name ^ "." ^ name; code }
  else Error (path ^ ": expected {-# COMPILE " ^ backend ^ " name = code #-}")

let read ~backend ~module_name ~path source : (Ir.foreign, string) result =
  let tokens = Lex.scan_literate ~path source in
  if Lex.has_errors tokens then Error (path ^ ": lexical error in pragmas")
  else
    let bindings = ref [] and blocks = ref [] and failure = ref None in
    for index = 0 to Lex.count tokens - 1 do
      if Lex.kind tokens index = Lex.Pragma then
        match pragma_words (Lex.text tokens index) with
        | "COMPILE", target, text when String.equal target backend -> (
            match binding ~backend ~module_name ~path text with
            | Ok binding -> bindings := binding :: !bindings
            | Error message -> failure := Some message)
        | "FOREIGN", target, code when String.equal target backend ->
            blocks := code :: !blocks
        | _ -> ()
    done;
    match !failure with
    | Some message -> Error message
    | None -> Ok { bindings = List.rev !bindings; blocks = List.rev !blocks }
