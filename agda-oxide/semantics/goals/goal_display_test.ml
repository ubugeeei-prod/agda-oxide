let describe, assert_eq, equal_string = Test.(describe, assert_eq, equal_string)

let collect ?max_output text =
  match Result.bind (Check.scan (Source.of_string text)) Check.parse with
  | Ok syntax ->
      Goals.collect ?max_output syntax ~check:(fun interact navigate ->
          Check.from_syntax ~interact ~navigate syntax)
  | Error (diagnostic : Check.diagnostic) -> Test.fail diagnostic.message

let source =
  "open import Agda.Builtin.Nat\n\
   postulate P : {A : Set} → A → Set\n\
   f : (n : Nat) → P n → Nat\n\
   f n p = ?\n"

let () =
  describe "goal display" @@ fun it ->
  it "should name each printed atom with its role" (fun () ->
      match (collect source).goals with
      | [ goal ] ->
          let p = List.nth goal.context 1 in
          equal_string ~expected:"P n" p.type_.text;
          assert_eq
            ~expected:
              [ (0, 1, Goals.Name Navigation.Postulate); (2, 3, Goals.Bound) ]
            (List.map
               (fun (span : Goals.span) -> (span.first, span.last, span.role))
               p.type_.spans)
      | _ -> Test.fail "expected one goal");
  it "should stop printing at its byte budget" (fun () ->
      match (collect ~max_output:3 source).goals with
      | [ goal ] ->
          (* The first text printed spends the three bytes; later ones are
             cut. *)
          let texts =
            goal.type_.text
            :: List.map
                 (fun (entry : Goals.entry) -> entry.type_.text)
                 goal.context
          in
          assert_eq ~expected:1
            (List.length (List.filter (fun text -> text <> "…") texts));
          Test.require
            (List.for_all
               (fun text -> List.mem text [ "…"; "Nat"; "P n" ])
               texts)
            "whole texts or an ellipsis"
      | _ -> Test.fail "expected one goal")
