module Fixture = Lsp_fixture_test

let describe, equal_string = Test.(describe, equal_string)
let object_, result, call = Fixture.(object_, result, call)
let initialize, open_document = Fixture.(initialize, open_document)
let params extra = object_ (("textDocument", Fixture.identifier) :: extra)

let () =
  describe "hints" @@ fun it ->
  let nat = "open import Agda.Builtin.Nat\n" in
  let start ?options text =
    let session = Lsp.create () in
    ignore
      (call session "initialize"
         (object_
            ([ ("capabilities", object_ []) ]
            @
            match options with
            | Some hints ->
                [
                  ( "initializationOptions",
                    object_
                      [ ("ag2o", object_ [ ("inlayHints", object_ hints) ]) ] );
                ]
            | None -> [])));
    ignore (open_document session text);
    (session, List.length (String.split_on_char '\n' text) - 1)
  in
  (* Each hint as its line, character, label and tooltip. *)
  let hints ?range (session, lines) =
    let range = Option.value range ~default:(Fixture.range (0, 0) (lines, 0)) in
    match
      result
        (call session "textDocument/inlayHint" (params [ ("range", range) ]))
    with
    | Json.Array hints ->
        List.map
          (fun hint ->
            let position = Fixture.field hint "position" in
            let integer name =
              Option.value ~default:(-1)
                (Option.bind (Json.member position name) Json.integer)
            in
            ( integer "line",
              integer "character",
              Json.render (Fixture.field hint "label"),
              Option.map Json.render (Json.member hint "tooltip") ))
          hints
    | other -> Test.fail (Json.render other)
  in
  it "should not repeat the types a signature shows" (fun () ->
      (* The clause's own variables are typed by the signature above. *)
      Test.assert_eq ~expected:[] (hints (start Fixture.valid));
      Test.assert_eq ~expected:[]
        (hints
           (start
              (nat ^ "f : {n : Nat} → Nat → Nat\nf {n} m = λ (k : Nat) → k\n"))));
  it "should show the types of variables inside patterns once" (fun () ->
      let session =
        start
          (nat
         ^ "f : Nat → Nat\n\
            f zero = zero\n\
            f (suc n) = n\n\
            g : Nat → Nat\n\
            g (suc n) = n\n\
            g zero = zero\n")
      in
      Test.assert_eq
        ~expected:[ (3, 8, "\": Nat\"", None); (5, 8, "\": Nat\"", None) ]
        (hints session);
      (* Only the requested range. *)
      Test.assert_eq
        ~expected:[ (5, 8, "\": Nat\"", None) ]
        (hints session ~range:(Fixture.range (4, 0) (6, 0))));
  it "should show with-patterns, lambda binders and local definitions"
    (fun () ->
      let session =
        start
          (nat
         ^ "w : Nat → Nat\n\
            w n with n\n\
            ... | k = k\n\
            l : Nat → Nat → Nat\n\
            l = λ x y → x\n\
            d : Nat\n\
            d = let y = 1 in y\n")
      in
      Test.assert_eq
        ~expected:
          [
            (3, 7, "\": Nat\"", None);
            (* One hint for the binder group [x y]. *)
            (5, 7, "\": Nat\"", None);
            (7, 9, "\": Nat\"", None);
          ]
        (hints session));
  it "should follow the client's options and shorten long types" (fun () ->
      let text =
        nat
        ^ "open import Agda.Builtin.Equality\n\
           f : Nat → Nat\n\
           f (suc n) = n\n\
           f zero = zero\n\
           e : (n : Nat) → n ≡ n → n ≡ n\n\
           e n p = (λ q → q) p\n"
      in
      Test.assert_eq ~expected:[]
        (hints (start ~options:[ ("patternVariables", Json.bool false) ] text));
      let session = start text in
      ignore
        (Fixture.notify (fst session) "workspace/didChangeConfiguration"
           (object_
              [
                ( "settings",
                  object_
                    [
                      ( "ag2o",
                        object_
                          [
                            ( "inlayHints",
                              object_ [ ("patternVariables", Json.bool false) ]
                            );
                          ] );
                    ] );
              ]));
      Test.assert_eq ~expected:[] (hints session);
      Test.assert_eq
        ~expected:
          [
            (3, 8, "\": Nat\"", None); (6, 12, "\": n …\"", Some "\": n ≡ n\"");
          ]
        (hints (start ~options:[ ("maxLength", Json.int 5) ] text)));
  it "should show each declaration's status" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      ignore
        (open_document session
           "id : (A : Set) → A → A\nid A x = ?\nU : Set₁\nU = Set\n");
      equal_string
        ~expected:
          "[{\"range\":{\"start\":{\"line\":0,\"character\":0},\"end\":{\"line\":0,\"character\":0}},\"command\":{\"title\":\"◯ \
           1 \
           goal\",\"command\":\"\"}},{\"range\":{\"start\":{\"line\":2,\"character\":0},\"end\":{\"line\":2,\"character\":0}},\"command\":{\"title\":\"✓ \
           checks\",\"command\":\"\"}}]"
        (Json.render
           (result (call session "textDocument/codeLens" (params [])))))
