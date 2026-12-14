let describe, require, fail = Test.(describe, require, fail)
let assert_eq, equal_string = Test.(assert_eq, equal_string)

let () =
  describe "recovery" @@ fun it ->
  let max_steps = 1_000_000 in
  let run ?max_steps:(limit = max_steps) ~navigate syntax =
    Check.from_syntax ~max_steps:limit ~navigate syntax
  in
  let recover ?max_errors text =
    match Check.parse (Result.get_ok (Check.scan (Source.of_string text))) with
    | Ok syntax ->
        ( text,
          Recovery.check ?max_errors ~max_steps ~path:"<source>" ~run syntax )
    | Error (diagnostic : Check.diagnostic) -> fail diagnostic.message
  in
  let line text (error : Check.diagnostic) =
    let rec count index lines =
      if index >= error.start then lines
      else count (index + 1) (if text.[index] = '\n' then lines + 1 else lines)
    in
    count 0 1
  in
  let show found =
    String.concat "; "
      (List.map (fun (line, text) -> string_of_int line ^ " " ^ text) found)
  in
  let same_messages ~expected actual =
    if expected <> actual then fail (show actual)
  in
  let messages (text, (outcome : Recovery.outcome)) =
    List.map
      (fun (error : Check.diagnostic) -> (line text error, error.message))
      outcome.errors
  in
  let prelude =
    "open import Agda.Builtin.Nat\nopen import Agda.Builtin.Bool\n"
  in
  it "should check an error-free source once and report no errors" (fun () ->
      let _, outcome = recover (prelude ^ "a : Nat\na = zero\n") in
      require (Result.is_ok outcome.result) "the source checks";
      assert_eq ~expected:[] outcome.errors);
  it "should report later errors and keep the first as the result" (fun () ->
      let text =
        prelude
        ^ "a : Nat\na = true\nb : Nat\nb = suc zero\nc : Bool\nc = zero\n"
      in
      let ((_, outcome) as recovered) = recover text in
      let plain = Check.run (Source.of_string text) in
      (match (outcome.result, plain) with
      | Error first, Error plain ->
          equal_string ~expected:plain.message first.message;
          assert_eq ~expected:plain.start first.start
      | _ -> fail "both checks fail");
      same_messages
        ~expected:[ (4, "Bool !=< Nat"); (8, "Nat !=< Bool") ]
        (messages recovered);
      let offset =
        let rec search index =
          if String.sub text index 8 = "suc zero" then index
          else search (index + 1)
        in
        search 0
      in
      match
        Navigation.find (Check.navigation_index outcome.navigation) ~offset
      with
      | Some occurrence ->
          equal_string ~expected:"Agda.Builtin.Nat.suc"
            occurrence.symbol.qualified
      | None -> fail "no occurrence after the first error");
  it "should skip a declaration that uses a failed one and continue" (fun () ->
      let recovered =
        recover
          (prelude ^ "a : Nat\na = true\nd : Nat\nd = a\ne : Bool\ne = zero\n")
      in
      (* [d] uses the failed [a]: the error at [a] explains it, and [e]
         is still checked. *)
      same_messages
        ~expected:[ (4, "Bool !=< Nat"); (8, "Nat !=< Bool") ]
        (messages recovered));
  it "should continue after errors in where, module, and mutual blocks"
    (fun () ->
      let recovered =
        recover
          (prelude
         ^ "f : Nat\n\
            f = g\n\
           \  where\n\
           \    g : Nat\n\
           \    g = true\n\
            module M where\n\
           \  x : Nat\n\
           \  x = false\n\
            mutual\n\
           \  p : Nat\n\
           \  p = q\n\
           \  q : Nat\n\
           \  q = true\n\
            last : Bool\n\
            last = 1\n")
      in
      match messages recovered with
      | [ (7, _); (10, _); (15, _); (17, _) ] -> ()
      | found ->
          fail
            (String.concat "; "
               (List.map
                  (fun (line, text) -> string_of_int line ^ " " ^ text)
                  found)));
  it "should blank every clause of an operator with its signature" (fun () ->
      let recovered =
        recover
          (prelude
         ^ "data Box : Set where\n\
           \  box : Nat → Box\n\
            infixr 5 _&_\n\
            _&_ : Box → Box → Nat\n\
            box m & box n = true\n\
            box m & b = m\n\
            after : Nat\n\
            after = zero\n")
      in
      same_messages ~expected:[ (7, "Bool !=< Nat") ] (messages recovered));
  it "should check the other clauses of a function past a failed one" (fun () ->
      let recovered =
        recover
          (prelude
         ^ "pick : Nat → Nat\n\
            pick zero = true\n\
            pick n = false\n\
            later : Bool\n\
            later = zero\n")
      in
      same_messages
        ~expected:
          [ (4, "Bool !=< Nat"); (5, "Bool !=< Nat"); (7, "Nat !=< Bool") ]
        (messages recovered));
  it "should keep a block's other declarations past an inner error" (fun () ->
      let recovered =
        recover
          (prelude
         ^ "start : Nat\n\
            start = zero\n\
            module M where\n\
           \  x : Nat\n\
           \  x = true\n\
           \  y : Bool\n\
           \  y = zero\n\
            f : Nat\n\
            f = g\n\
           \  where\n\
           \    g : Nat\n\
           \    g = false\n\
            h : Nat → Nat\n\
            h zero = zero\n\
            h (suc n) = true\n")
      in
      same_messages
        ~expected:
          [
            (7, "Bool !=< Nat");
            (9, "Nat !=< Bool");
            (14, "Bool !=< Nat");
            (17, "Bool !=< Nat");
          ]
        (messages recovered));
  it "should stop at the error budget" (fun () ->
      let recovered =
        recover ~max_errors:2
          (prelude ^ "a : Nat\na = true\nb : Nat\nb = true\nc : Nat\nc = true\n")
      in
      assert_eq ~expected:2 (List.length (messages recovered)));
  it "should not recover from an error outside the source's declarations"
    (fun () ->
      let _, outcome = recover "open import Missing\nx : Set\nx = Set\n" in
      assert_eq ~expected:1 (List.length outcome.errors))
