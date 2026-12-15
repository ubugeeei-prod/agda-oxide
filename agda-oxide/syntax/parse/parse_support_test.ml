let require, fail, failf, assert_eq = Test.(require, fail, failf, assert_eq)
let scan text = Lex.scan (Source.of_string text)
let parse text = Parse.parse (scan text)
let declarations text = Parse.declarations (parse text)

let rejects text fragment =
  match parse text with
  | _ -> failf "accepted %S" text
  | exception Parse.Error { message; _ } ->
      let size = String.length fragment in
      let rec search position =
        position + size <= String.length message
        && (String.sub message position size = fragment || search (position + 1))
      in
      require (search 0) (Printf.sprintf "unexpected message: %s" message)

let rejects_at text token message =
  match parse text with
  | exception Parse.Error error ->
      assert_eq ~expected:{ Parse.token; message } error
  | _ -> failf "accepted %S" text

let clause (declaration : Parse.declaration) =
  match declaration.decl with
  | Parse.Clause clause -> clause
  | _ -> fail "expected a clause"
