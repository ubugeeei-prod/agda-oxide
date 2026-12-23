let scan text = Lex.scan (Source.of_string text)
let parse text = Parse.parse (scan text)

let concrete source =
  let rec after_header = function
    | "concrete" :: rows -> String.concat "\n" rows
    | _ :: rows -> after_header rows
    | [] -> Test.fail "missing concrete section"
  in
  Lossless_dump.render (parse source)
  |> String.split_on_char '\n' |> after_header
