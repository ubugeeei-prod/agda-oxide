let fail, failf = Test.(fail, failf)
let assert_eq, invalid_argument = Test.(assert_eq, invalid_argument)
let require = Test.require

let sample =
  {|
module Demo where
open import Agda.Builtin.Equality

data Choice : Set where
  left : Choice
  right : Choice

choose : {A : Set} → Choice → A → A → A
choose left x y = x
choose right x y = y

record Box (A : Set) : Set where
  constructor box
  field unbox : A

contents : {A : Set} → Box A → A
contents value = Box.unbox value

left-rule : {A : Set} (x y : A) → choose left x y ≡ x
left-rule x y = refl
|}

let checked ?(path = "Demo.agda") text =
  match Check.run ~path (Source.of_string text) with
  | Ok result -> result
  | Error diagnostic ->
      failf "check failed at %d:%d: %s" diagnostic.line diagnostic.column
        diagnostic.message

let rendered result =
  match Hir_dump.render result with
  | Ok text -> text
  | Error error -> fail (Hir_dump.error_message error)

let register_names it =
  it
    "should distinguish overloaded constructor occurrences by declaration order"
    (fun () ->
      let lines =
        checked
          {|
module Demo where
data First : Set where
  same : First
data Second : Set where
  same : Second
first : First
first = same
second : Second
second = same
|}
        |> rendered |> String.split_on_char '\n'
      in
      require
        (List.exists (String.starts_with ~prefix:"ctor #Demo.same : ") lines)
        "missing first occurrence";
      require
        (List.exists (String.starts_with ~prefix:"ctor #Demo.same#2 : ") lines)
        "missing second occurrence";
      require
        (List.mem "  return #Demo.same#2" lines)
        "the second reference did not retain its identity");
  it "should quote sigils and arrows in names and escape terminal controls"
    (fun () ->
      let examples =
        [
          ("λ#@→ ", "λ#@→ ");
          ("\"\n\r\t\027\127\255", "\\\"\\n\\r\\t\\x1b\\x7f\\xff");
          ("\u{0080}\u{009f}\u{00a0}", "\\u{80}\\u{9f}\u{00a0}");
          ("\u{061c}", "\\u{61c}");
          ( "\u{200a}\u{200b}\u{200f}\u{2010}",
            "\u{200a}\\u{200b}\\u{200f}\u{2010}" );
          ( "\u{2027}\u{2028}\u{202e}\u{202f}",
            "\u{2027}\\u{2028}\\u{202e}\u{202f}" );
          ( "\u{205f}\u{2060}\u{206f}\u{2070}",
            "\u{205f}\\u{2060}\\u{206f}\u{2070}" );
          ("\u{feff}", "\\u{feff}");
        ]
      in
      let name select = List.map select examples |> String.concat "-" in
      let text =
        checked
          ~path:(name fst ^ ".virtual")
          "id : {A : Set} → A → A\nid x = x\n"
        |> rendered
      in
      require
        (List.exists
           (String.starts_with ~prefix:("fn @\"" ^ name snd ^ ".id\" : "))
           (String.split_on_char '\n' text))
        "the quoted name did not preserve visible text and escape controls";
      require (not (String.contains text '\027')) "raw escape byte in dump");
  it "should quote a name for each reserved character on its own" (fun () ->
      let examples =
        [
          ("AZaz09'-_", "@AZaz09'-_.id");
          ("x[", "@\"x[.id\"");
          ("x{", "@\"x{.id\"");
          ("x:", "@\"x:.id\"");
          ("xλ", "@\"xλ.id\"");
          ("xμ", "@xμ.id");
          ("x←", "@\"x←.id\"");
          ("x⇿", "@\"x⇿.id\"");
          ("x∀", "@x∀.id");
          ("x⟨", "@\"x⟨.id\"");
          ("x⟩", "@\"x⟩.id\"");
          ("x\u{00a0}", "@\"x\u{00a0}.id\"");
          ("x\u{200d}", "@\"x\\u{200d}.id\"");
        ]
      in
      List.iter
        (fun (name, reference) ->
          let text =
            checked ~path:(name ^ ".virtual")
              "id : {A : Set} → A → A\nid x = x\n"
            |> rendered
          in
          let prefix = "fn " ^ reference ^ " : " in
          require
            (List.exists
               (String.starts_with ~prefix)
               (String.split_on_char '\n' text))
            (Printf.sprintf "expected %S for %S, got:\n%s" prefix name text))
        examples)

let register_limits it =
  it "should enforce exact limits on case trees and metavariable solutions"
    (fun () ->
      let result = checked sample in
      let actual = rendered result in
      let bytes = String.length actual in
      (* Fixed budgets for the checked snapshot above, including its imported
         definitions, case branches, and metavariable solutions. *)
      let nodes = 191 and depth = 13 in
      assert_eq ~expected:(Ok actual)
        (Hir_dump.render ~max_bytes:bytes ~max_nodes:nodes ~max_depth:depth
           result);
      List.iter
        (fun max_bytes ->
          assert_eq ~expected:(Error Hir_dump.Output_limit)
            (Hir_dump.render ~max_bytes result))
        [ 0; bytes - 1 ];
      List.iter
        (fun max_nodes ->
          assert_eq ~expected:(Error Hir_dump.Node_limit)
            (Hir_dump.render ~max_nodes result))
        [ 0; nodes - 1 ];
      List.iter
        (fun max_depth ->
          assert_eq ~expected:(Error Hir_dump.Depth_limit)
            (Hir_dump.render ~max_depth result))
        [ 0; depth - 1 ]);
  it "should name each exceeded limit in its message" (fun () ->
      assert_eq
        ~expected:
          [
            "HIR dump exceeded its byte limit";
            "HIR dump exceeded its node limit";
            "HIR dump exceeded its depth limit";
          ]
        (List.map Hir_dump.error_message
           [ Hir_dump.Output_limit; Node_limit; Depth_limit ]));
  it "should accept the exact node and depth limits of a single axiom"
    (fun () ->
      let result = checked "module Demo where\npostulate T : Set\n" in
      (* The traversal visits the definition, its sort, and the sort's level.
         The level is at depth two. *)
      assert_eq
        ~expected:(Ok (rendered result))
        (Hir_dump.render ~max_nodes:3 ~max_depth:2 result);
      assert_eq ~expected:(Error Hir_dump.Node_limit)
        (Hir_dump.render ~max_nodes:2 result);
      assert_eq ~expected:(Error Hir_dump.Depth_limit)
        (Hir_dump.render ~max_depth:1 result))

let register_overrides it =
  it "should reject invalid budget overrides" (fun () ->
      let result = checked "module Demo where\n" in
      invalid_argument (fun () ->
          ignore (Hir_dump.render ~max_bytes:(-1) result));
      invalid_argument (fun () ->
          ignore (Hir_dump.render ~max_bytes:((1024 * 1024) + 1) result));
      invalid_argument (fun () ->
          ignore (Hir_dump.render ~max_nodes:(-1) result));
      invalid_argument (fun () ->
          ignore (Hir_dump.render ~max_nodes:200_001 result));
      invalid_argument (fun () ->
          ignore (Hir_dump.render ~max_depth:(-1) result));
      invalid_argument (fun () ->
          ignore (Hir_dump.render ~max_depth:257 result)))
