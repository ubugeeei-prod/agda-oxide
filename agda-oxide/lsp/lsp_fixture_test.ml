(* Shared requests and assertions for the LSP protocol suites. *)
let object_ = Json.object_
let field value name = Option.get (Json.member value name)
let int_field value name = Option.get (Json.integer (field value name))
let messages (step : Lsp.step) = step.messages
let render_messages values = String.concat "\n" (List.map Json.render values)

let only step =
  match messages step with
  | [ value ] -> value
  | _ -> Test.fail "expected one protocol message"

let result step = field (only step) "result"
let error_code step = int_field (field (only step) "error") "code"

let call ?(id = 7) session method_ params =
  Lsp.handle session
    (object_
       [
         ("jsonrpc", Json.string "2.0");
         ("id", Json.int id);
         ("method", Json.string method_);
         ("params", params);
       ])

let notify session method_ params =
  Lsp.handle session (Json_rpc.notification ~method_ params)

let initialize session =
  call session "initialize" (object_ [ ("capabilities", object_ []) ])

let uri = "file:///identity.agda"
let identifier = object_ [ ("uri", Json.string uri) ]
let valid = "id : (A : Set) → A → A\nid A x = x\n"
let goal = "id : (A : Set) → A → A\nid A x = ?\n"

let open_document session ?(version = 1) text =
  notify session "textDocument/didOpen"
    (object_
       [
         ( "textDocument",
           object_
             [
               ("uri", Json.string uri);
               ("languageId", Json.string "agda");
               ("version", Json.int version);
               ("text", Json.string text);
             ] );
       ])

let change session version changes =
  notify session "textDocument/didChange"
    (object_
       [
         ( "textDocument",
           object_ [ ("uri", Json.string uri); ("version", Json.int version) ]
         );
         ("contentChanges", Json.array changes);
       ])

let replace session version text =
  change session version [ object_ [ ("text", Json.string text) ] ]

let range first last =
  let position (line, character) =
    object_ [ ("line", Json.int line); ("character", Json.int character) ]
  in
  object_ [ ("start", position first); ("end", position last) ]

let edit first last text =
  object_ [ ("range", range first last); ("text", Json.string text) ]

let document_params = object_ [ ("textDocument", identifier) ]

let format_fields =
  [
    ("textDocument", identifier);
    ( "options",
      object_ [ ("tabSize", Json.int 2); ("insertSpaces", Json.bool true) ] );
  ]

let format_params = object_ format_fields
