let assert_eq, equal_string = Test.(assert_eq, equal_string)

(* The goals of a source after an editor check. *)

let syntax text =
  match Result.bind (Check.scan (Source.of_string text)) Check.parse with
  | Ok syntax -> syntax
  | Error (diagnostic : Check.diagnostic) -> Test.fail diagnostic.message

let collect ?max_output text =
  let syntax = syntax text in
  Goals.collect ?max_output syntax ~check:(fun interact navigate ->
      Check.from_syntax ~interact ~navigate syntax)

let text (display : Goals.display) = display.text

let context (goal : Goals.goal) =
  List.map
    (fun (entry : Goals.entry) ->
      (entry.name, text entry.type_, Option.map text entry.value))
    goal.context

(* Each span as its text, its role, and the line of its declaration. *)
let spans (display : Goals.display) =
  List.map
    (fun (span : Goals.span) ->
      ( String.sub display.text span.first (span.last - span.first),
        span.role,
        Option.map
          (fun (site : Navigation.site) ->
            String.sub (Source.bytes site.source) site.site_start
              site.site_length)
          span.site ))
    display.spans

let source =
  "open import Agda.Builtin.Nat\n\
   postulate P : {A : Set} → A → Set\n\
   f : (n : Nat) → P n → Nat\n\
   f n p = ?\n"

let register it =
  it "should name each printed atom with its kind and declaration" (fun () ->
      let result =
        collect
          "open import Agda.Builtin.Nat\n\
           postulate P : {A : Set} → A → Set\n\
           data Fin : Nat → Set where\n\
          \  fz : {n : Nat} → Fin (suc n)\n\
           f : (n : Nat) → P n → Fin (suc n)\n\
           f n p = {! fz !}\n\
           g : Nat → Nat\n\
           g k = ?\n"
      in
      assert_eq ~expected:None result.failure;
      match result.goals with
      | [ first; _ ] ->
          (* As Agda, hidden arguments are not shown. *)
          assert_eq
            ~expected:[ ("n", "Nat", None); ("p", "P n", None) ]
            (context first);
          assert_eq
            ~expected:
              [
                ("Fin", Goals.Name Navigation.Datatype, Some "Fin");
                ("suc", Goals.Name Navigation.Constructor, Some "suc");
                ("n", Goals.Bound, None);
              ]
            (spans first.type_);
          assert_eq
            ~expected:
              [
                ("P", Goals.Name Navigation.Postulate, Some "P");
                ("n", Goals.Bound, None);
              ]
            (spans (List.nth first.context 1).type_)
      | _ -> Test.fail "expected two goals");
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
      | _ -> Test.fail "expected one goal");
  it "should move spans along when displays are joined" (fun () ->
      let span first last =
        { Goals.first; last; role = Goals.Bound; site = None }
      in
      let joined =
        Goals.concat
          [
            Goals.plain "Goal: ";
            { text = "x"; spans = [ span 0 1 ] };
            { text = " y"; spans = [ span 1 2 ] };
          ]
      in
      equal_string ~expected:"Goal: x y" joined.text;
      assert_eq
        ~expected:[ (6, 7); (8, 9) ]
        (List.map
           (fun (span : Goals.span) -> (span.first, span.last))
           joined.spans))
