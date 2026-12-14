type js_string
type js_object
type js_function

external expression : string -> js_object = "caml_pure_js_expr"
external string_to_js : string -> js_string = "caml_jsstring_of_string"
external string_from_js : js_string -> string = "caml_string_of_jsstring"

external callback : (js_string -> js_string) -> js_function
  = "caml_js_wrap_callback"

external set_property : js_object -> string -> js_function -> unit
  = "caml_js_set"

let () =
  let session = Lsp.create () in
  let receive body =
    let { Lsp.messages; _ } = Lsp.receive session (string_from_js body) in
    string_to_js ("[" ^ String.concat "," (List.map Lsp.encode messages) ^ "]")
  in
  set_property (expression "globalThis") "agxReceive" (callback receive)
