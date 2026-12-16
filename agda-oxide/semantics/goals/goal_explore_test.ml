let describe, equal_string, require = Test.(describe, equal_string, require)

let collect text =
  match Result.bind (Check.scan (Source.of_string text)) Check.parse with
  | Ok syntax ->
      Goals.collect syntax ~check:(fun interact navigate ->
          Check.from_syntax ~interact ~navigate syntax)
  | Error (diagnostic : Check.diagnostic) -> Test.fail diagnostic.message

let () =
  describe "goal explore" @@ fun it ->
  let result =
    collect
      "open import Agda.Builtin.Nat\n\
       postulate P : {A : Set} → A → Set\n\
       f : (n : Nat) → P n → Nat\n\
       f n p = ?\n"
  in
  let explore part steps =
    match Goals.explore result ~goal:0 part steps with
    | Ok (shown : Goals.display) -> shown.text
    | Error message -> "error: " ^ message
  in
  it "should show hidden arguments and the types of atoms" (fun () ->
      equal_string ~expected:"P {Nat} n"
        (explore (Goals.Entry_type 1) [ Goals.Act Goals.Implicit ]);
      equal_string ~expected:"Nat"
        (explore (Goals.Entry_type 1) [ Goals.Atom 1; Goals.Act Goals.Type ]);
      equal_string ~expected:"{A : Set} → A → Set"
        (explore (Goals.Entry_type 1) [ Goals.Atom 0; Goals.Act Goals.Type ]));
  it "should refuse what it cannot explore" (fun () ->
      require
        (String.starts_with ~prefix:"error:"
           (explore (Goals.Entry_type 1)
              [ Goals.Atom 0; Goals.Act Goals.Unfold ]))
        "a postulate does not unfold";
      require
        (String.starts_with ~prefix:"error:" (explore (Goals.Entry_type 7) []))
        "an unknown entry";
      require
        (String.starts_with ~prefix:"error:"
           (explore Goals.Goal_type
              (List.init 40 (fun _ -> Goals.Act Goals.Implicit))))
        "too many steps")
