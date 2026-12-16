module Fixture = Lsp_fixture_test

let describe, assert_eq, equal_int, equal_string =
  Test.(describe, assert_eq, equal_int, equal_string)

let object_, field, result, call = Fixture.(object_, field, result, call)
let initialize = Fixture.initialize
let messages, only, open_document = Fixture.(messages, only, open_document)
let goal, document_params, uri = Fixture.(goal, document_params, uri)
let text value name = Json.render (field value name)
let error_code = Fixture.error_code

let open_text session ?(version = 1) text =
  ignore (open_document session ~version text)

let command ?(id = 9) ?expression ?(version = 1) session name goal =
  call ~id session "workspace/executeCommand"
    (object_
       [
         ("command", Json.string name);
         ( "arguments",
           Json.array
             [
               object_
                 ([
                    ("uri", Json.string uri);
                    ("version", Json.int version);
                    ("goal", Json.string goal);
                  ]
                 @
                 match expression with
                 | Some text -> [ ("expression", Json.string text) ]
                 | None -> []);
             ] );
       ])

let shown_display step =
  match Json.member (only step) "error" with
  | Some error -> Test.fail (Json.render error)
  | None -> field (result step) "result"

(* The text of a query's display. *)
let shown step = Json.render (field (shown_display step) "text")

(* Each span of a display as its UTF-16 range, kind, and declaration as a
   URI and line. *)
let spans display =
  match Json.member display "spans" with
  | Some (Json.Array spans) ->
      List.map
        (fun span ->
          let declaration definition =
            Json.render (field definition "uri")
            ^ ":"
            ^ Json.render
                (field (field (field definition "range") "start") "line")
          in
          ( Json.render (field span "start"),
            Json.render (field span "end"),
            Json.render (field span "kind"),
            Option.map declaration (Json.member span "definition") ))
        spans
  | _ -> []

(* The [newText] of the edit a command proposes without applying it. *)
let proposed step =
  let edit = field (result step) "edit" in
  match field edit "documentChanges" with
  | Json.Array [ change ] -> (
      match field change "edits" with
      | Json.Array [ edit ] -> Json.render (field edit "newText")
      | _ -> Test.fail "expected one edit")
  | _ -> Test.fail "expected one document change"

let nat = "open import Agda.Builtin.Nat\n"

let run () =
  describe "lsp commands" @@ fun it ->
  it "should show a goal and its context as Agda does" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session goal;
      equal_string
        ~expected:
          ("\"Goal: A\\n"
          ^ String.concat "" (List.init 60 (fun _ -> "—"))
          ^ "\\nx : A\\nA : Set\"")
        (shown (command session "ag2o.goalTypeAndContext" "0"));
      (* The goal buffer keeps the names of the types it joins. *)
      assert_eq
        ~expected:
          [
            ("6", "7", "\"bound\"", None);
            ("73", "74", "\"bound\"", None);
            ("79", "82", "\"keyword\"", None);
          ]
        (spans (shown_display (command session "ag2o.goalTypeAndContext" "0"))));
  it "should infer and normalise an expression at a goal" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat\nf n = ?\n");
      equal_string ~expected:"\"Nat\""
        (shown (command session "ag2o.inferType" "0" ~expression:"n + 1"));
      equal_string ~expected:"\"5\""
        (shown (command session "ag2o.normalize" "0" ~expression:"2 + 3"));
      assert_eq
        ~expected:
          [
            ( "0",
              "3",
              "\"datatype\"",
              Some "\"agx-builtin:/Agda.Builtin.Nat.agda\":7" );
          ]
        (spans
           (shown_display
              (command session "ag2o.inferType" "0" ~expression:"n + 1"))));
  it "should give a checked expression and refuse an ill-typed one" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat\nf n = {! suc n !}\n");
      equal_string ~expected:"\"suc n\""
        (proposed (command session "ag2o.give" "0"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.give" "0" ~expression:"Nat"));
      equal_int ~expected:(-32602)
        (error_code (command session "ag2o.give" "0" ~version:2));
      equal_int ~expected:(-32602)
        (error_code (command session "ag2o.give" "7")));
  it "should parenthesize a given argument only once" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat → Nat\nf m n = suc {! !}\n");
      equal_string ~expected:"\"(suc n)\""
        (proposed (command session "ag2o.give" "0" ~expression:"suc n"));
      equal_string ~expected:"\"(suc n)\""
        (proposed (command session "ag2o.give" "0" ~expression:"(suc n)"));
      equal_string ~expected:"\"((suc) (n))\""
        (proposed (command session "ag2o.give" "0" ~expression:"(suc) (n)")));
  it "should refine by introduction or by applying to new goals" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat ^ "f : Nat → Nat\nf = ?\ng : Nat\ng = ?\nh : Nat → Nat\nh n = ?\n");
      equal_string ~expected:"\"λ x → ?\""
        (proposed (command session "ag2o.refine" "0"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.refine" "1"));
      equal_string ~expected:"\"suc ?\""
        (proposed (command session "ag2o.refine" "1" ~expression:"suc"));
      equal_string ~expected:"\"_+_ n ?\""
        (proposed (command session "ag2o.refine" "2" ~expression:"_+_ n")));
  it "should apply an edit through the client and report the outcome" (fun () ->
      let session = Lsp.create () in
      ignore
        (call session "initialize"
           (object_
              [
                ( "capabilities",
                  object_
                    [ ("workspace", object_ [ ("applyEdit", Json.bool true) ]) ]
                );
              ]));
      open_text session goal;
      let request =
        only (command ~id:11 session "ag2o.give" "0" ~expression:"x")
      in
      equal_string ~expected:"\"workspace/applyEdit\"" (text request "method");
      let answer =
        Lsp.handle session
          (object_
             [
               ("jsonrpc", Json.string "2.0");
               ("id", field request "id");
               ("result", object_ [ ("applied", Json.bool true) ]);
             ])
      in
      equal_string ~expected:"11" (text (only answer) "id");
      equal_string ~expected:"{\"applied\":true}" (text (only answer) "result"))
