(* Prints the input table the language server serves as
   [ag2o/abbreviations], for the editors' bundled abbreviations.json. *)

let () =
  print_string
    (Json.render ~max_bytes:(1 lsl 24) ~max_nodes:(1 lsl 20) (Input.json ()));
  print_newline ()
