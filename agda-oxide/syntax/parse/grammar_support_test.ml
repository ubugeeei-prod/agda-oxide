let require, failf = Test.(require, failf)
let cursor text = Cursor.cursor_of (Lex.scan (Source.of_string text))
let expression text = Grammar.expression (cursor text)

let rejects text fragment =
  match expression text with
  | _ -> failf "accepted %S" text
  | exception Concrete.Error { message; _ } ->
      require
        (String.length fragment <= String.length message
        && String.sub message 0 (String.length fragment) = fragment)
        (Printf.sprintf "expected %S, got %S" fragment message)
