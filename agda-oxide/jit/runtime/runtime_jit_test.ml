module Runtime = Runtime_jit
module ScalarPrograms = Scalar_programs_test

let describe, assert_eq = Test.(describe, assert_eq)

let () =
  describe "runtime_jit" @@ fun it ->
  let corpus = lazy (ScalarPrograms.generate ()) in
  it "should agree with every natural evaluator witness" (fun () ->
      let checked, cases, _ = Lazy.force corpus in
      assert_eq ~expected:10080 (List.length cases);
      List.iter
        (fun (case : ScalarPrograms.case) ->
          assert_eq ~expected:(Ok (Runtime.Nat case.expected))
            (Runtime.run checked ~entry:case.entry))
        cases);
  it "should agree with every Boolean evaluator witness" (fun () ->
      let checked, _, cases = Lazy.force corpus in
      assert_eq ~expected:3250 (List.length cases);
      List.iter
        (fun (case : ScalarPrograms.case) ->
          assert_eq
            ~expected:(Ok (Runtime.Bool (case.expected = 1)))
            (Runtime.run checked ~entry:case.entry))
        cases);
  let check body =
    let source =
      Source.of_string
        ("module example where\n\
          open import Agda.Builtin.Bool\n\
          open import Agda.Builtin.Nat\n" ^ body)
    in
    match Check.run ~path:"example.agda" source with
    | Ok checked -> checked
    | Error diagnostic -> Test.fail diagnostic.message
  in
  let last checked = Check.Hir.global_count checked - 1 in
  it "should check active rewrite heads without rejecting unrelated rules"
    (fun () ->
      let run rule =
        let source =
          Source.of_string
            ({|{-# OPTIONS --rewriting #-}
module rewritten where
import Agda.Builtin.Nat as N
import Agda.Builtin.Equality as E
import Agda.Builtin.Equality.Rewrite
postulate f : N.Nat → N.Nat
postulate peel : (n : N.Nat) → E._≡_ (|}
           ^ rule
           ^ {| n) n
{-# REWRITE peel #-}
value : N.Nat
value = N.suc N.zero
main : N.Nat
main = value
|}
            )
        in
        match Check.run ~path:"rewritten.agda" source with
        | Error d -> Test.fail d.message
        | Ok checked ->
            assert_eq ~expected:true (Check.Hir.rewriting_active checked);
            Runtime.run checked ~entry:(last checked)
      in
      assert_eq ~expected:(Ok (Runtime.Nat 1)) (run "f");
      assert_eq
        ~expected:
          (Error
             (Scalar.Unsupported_entry
                "natural definition has active rewrite rules"))
        (run "N.suc"));
  it "should specialize nested calls and decreasing natural recursion"
    (fun () ->
      let body =
        {|copy : Nat → Nat
copy zero = zero
copy (suc n) = suc (copy n)
sum : Nat → Nat → Nat
sum zero acc = acc
sum (suc n) acc = sum n (acc + suc n)
|}
      in
      let run main =
        let checked = check (body ^ "main : Nat\nmain = " ^ main ^ "\n") in
        Runtime.run checked ~entry:(last checked)
      in
      assert_eq ~expected:(Ok (Runtime.Nat 3)) (run "copy 3");
      assert_eq ~expected:(Ok (Runtime.Nat 24)) (run "sum (copy 5) (copy 9)");
      assert_eq ~expected:(Error Scalar.visit_limit) (run "copy 1000000"));
  it "should guard hidden branches and discarded natural intermediates"
    (fun () ->
      let run body =
        let checked = check body in
        Runtime.run checked ~entry:(last checked)
      in
      assert_eq
        ~expected:
          (Error
             (Scalar.Unsupported_entry "expected a closed natural definition"))
        (run
           {|postulate unknown : Nat
select : Nat → Nat
select zero = 0
select (suc n) = unknown
main : Nat
main = select 0
|});
      assert_eq ~expected:(Error Scalar.out_of_range)
        (run
           (Printf.sprintf
              "discard : Nat → Nat\n\
               discard n = 0\n\
               main : Nat\n\
               main = discard (%d + 1)\n"
              max_int)));
  it "should specialize every unary Boolean truth table at either binding time"
    (fun () ->
      List.iter
        (fun (no, yes) ->
          let b = string_of_bool in
          let source =
            Printf.sprintf
              "main : Bool → Bool\nmain false = %s\nmain true = %s\n" (b no)
              (b yes)
          in
          let checked = check source in
          let entry = last checked in
          let residual =
            Result.get_ok (Runtime.specialize checked ~entry ~argument:None)
          in
          assert_eq
            ~expected:
              (if no = yes then Runtime.Constant (Bool no)
               else Runtime.Select { if_false = Bool no; if_true = Bool yes })
            residual;
          let program =
            Result.get_ok (Runtime.prepare (Runtime.session checked) ~entry)
          in
          List.iter
            (fun input ->
              let expected = Runtime.Bool (if input then yes else no) in
              assert_eq ~expected (Runtime.call program input);
              assert_eq ~expected (Runtime.interpret residual input);
              assert_eq ~expected:(Ok (Runtime.Constant expected))
                (Runtime.specialize checked ~entry ~argument:(Some input)))
            [ false; true ])
        [ (false, false); (false, true); (true, false); (true, true) ]);
  it "should specialize constant and varying natural results" (fun () ->
      List.iter
        (fun (body, expected) ->
          let checked = check ("main : Bool → Nat\n" ^ body) in
          assert_eq ~expected:(Ok expected)
            (Runtime.specialize checked ~entry:(last checked) ~argument:None))
        [
          ("main _ = 42\n", Runtime.Constant (Nat 42));
          ( "main false = 6 * 7\nmain true = 0\n",
            Runtime.Select { if_false = Nat 42; if_true = Nat 0 } );
        ]);
  let nat_aliases count =
    String.concat ""
      (List.init count (fun i ->
           Printf.sprintf "a%d : Nat\na%d = a%d\n" (i + 1) (i + 1) i))
  in
  it "should charge a shared natural body at both indices" (fun () ->
      let checked =
        check
          ("a0 : Nat\na0 = 42\n" ^ nat_aliases 127
         ^ "exact : Bool → Nat\n\
            exact _ = a126\n\
            over : Bool → Nat\n\
            over _ = a127\n")
      in
      let entry = last checked - 1 in
      let session = Runtime.session checked in
      let program = Result.get_ok (Runtime.prepare session ~entry) in
      List.iter
        (fun b ->
          assert_eq ~expected:(Runtime.Nat 42) (Runtime.call program b);
          assert_eq ~expected:(Ok (Runtime.Constant (Nat 42)))
            (Runtime.specialize checked ~entry ~argument:(Some b));
          assert_eq ~expected:(Error Scalar.visit_limit)
            (Runtime.specialize checked ~entry:(entry + 1) ~argument:(Some b)))
        [ false; true ];
      assert_eq ~expected:(Error Scalar.visit_limit)
        (Runtime.prepare session ~entry:(entry + 1)));
  it
    "should report a late unsupported natural before charging its repeated cost"
    (fun () ->
      let checked =
        check
          ("postulate a0 : Nat\n" ^ nat_aliases 128
         ^ "main : Bool → Nat\nmain _ = a128\n")
      in
      assert_eq
        ~expected:
          (Error
             (Scalar.Unsupported_entry "expected a closed natural definition"))
        (Runtime.prepare (Runtime.session checked) ~entry:(last checked)));
  it "should charge a repeated natural operand before finishing either result"
    (fun () ->
      let branches name alias =
        Printf.sprintf
          "%s : Bool → Nat\n%s false = a%d + 1\n%s true = 2 * a%d\n" name name
          alias name alias
      in
      let checked =
        check
          ("a0 : Nat\na0 = 42\n" ^ nat_aliases 124 ^ branches "exact" 123
         ^ branches "over" 124)
      in
      let entry = last checked - 1 in
      let session = Runtime.session checked in
      let code = Result.get_ok (Runtime.prepare session ~entry) in
      List.iter
        (fun (b, n) ->
          assert_eq ~expected:(Runtime.Nat n) (Runtime.call code b);
          assert_eq ~expected:(Ok (Runtime.Constant (Nat n)))
            (Runtime.specialize checked ~entry ~argument:(Some b));
          assert_eq ~expected:(Error Scalar.visit_limit)
            (Runtime.specialize checked ~entry:(entry + 1) ~argument:(Some b)))
        [ (false, 43); (true, 84) ];
      assert_eq ~expected:(Error Scalar.visit_limit)
        (Runtime.prepare session ~entry:(entry + 1)));
  it "should use each referenced declaration in an indexed natural family"
    (fun () ->
      let checked =
        check
          "F : Bool → Set\n\
           F false = Nat\n\
           F true = Nat\n\
           x : Nat\n\
           x = 2\n\
           y : Nat\n\
           y = 7\n\
           main : (b : Bool) → F b\n\
           main false = x * x\n\
           main true = (y + x) * y\n"
      in
      assert_eq
        ~expected:(Ok (Runtime.Select { if_false = Nat 4; if_true = Nat 63 }))
        (Runtime.specialize checked ~entry:(last checked) ~argument:None));
  it "should check the operation on a reused natural in the unselected arm"
    (fun () ->
      let checked =
        check
          (Printf.sprintf
             "x : Nat\n\
              x = %d\n\
              main : Bool → Nat\n\
              main false = x - 1\n\
              main true = suc x\n"
             max_int)
      in
      assert_eq ~expected:(Error Scalar.out_of_range)
        (Runtime.specialize checked ~entry:(last checked) ~argument:(Some false)));
  it "should preserve the return type at each index across eviction and edits"
    (fun () ->
      let family = "F : Bool → Set\nF false = Nat\nF true = Bool\n" in
      let entry name number =
        Printf.sprintf "%s : (b : Bool) → F b\n%s false = %d\n%s true = false\n"
          name name number name
      in
      let source number =
        family
        ^ String.concat ""
            (List.init 17 (fun i -> entry ("f" ^ string_of_int i) (number + i)))
      in
      let checked = check (source 42) in
      let session = Runtime.session checked in
      let id = last checked - 16 in
      let first = Result.get_ok (Runtime.prepare session ~entry:id) in
      Test.require
        (Result.get_ok (Runtime.prepare session ~entry:id) == first)
        "warm handle changed";
      let other = Result.get_ok (Runtime.prepare session ~entry:(id + 16)) in
      let revision = check (source 7) in
      let edited =
        Result.get_ok (Runtime.prepare (Runtime.session revision) ~entry:id)
      in
      Gc.full_major ();
      Test.require (fst (Runtime.origin first) == checked) "lost original HIR";
      assert_eq ~expected:(Runtime.Nat 42) (Runtime.call first false);
      assert_eq ~expected:(Runtime.Nat 58) (Runtime.call other false);
      assert_eq ~expected:(Runtime.Nat 7) (Runtime.call edited false);
      assert_eq ~expected:(Runtime.Bool false) (Runtime.call first true));
  it "should distinguish equal word payloads at different result types"
    (fun () ->
      List.iter
        (fun (no_ty, no_body, no, yes_ty, yes_body, yes) ->
          let checked =
            check
              (Printf.sprintf
                 "F : Bool → Set\n\
                  F false = %s\n\
                  F true = %s\n\
                  main : (b : Bool) → F b\n\
                  main false = %s\n\
                  main true = %s\n"
                 no_ty yes_ty no_body yes_body)
          in
          let entry = last checked in
          assert_eq
            ~expected:(Ok (Runtime.Select { if_false = no; if_true = yes }))
            (Runtime.specialize checked ~entry ~argument:None);
          let program =
            Result.get_ok (Runtime.prepare (Runtime.session checked) ~entry)
          in
          List.iter
            (fun (b, expected) ->
              assert_eq ~expected (Runtime.call program b);
              assert_eq ~expected:(Ok (Runtime.Constant expected))
                (Runtime.specialize checked ~entry ~argument:(Some b)))
            [ (false, no); (true, yes) ])
        [
          ("Nat", "0", Runtime.Nat 0, "Bool", "false", Runtime.Bool false);
          ("Bool", "true", Runtime.Bool true, "Nat", "1", Runtime.Nat 1);
        ]);
  it
    "should report overflow in the other indexed arm before publishing a result"
    (fun () ->
      let checked =
        check
          (Printf.sprintf
             "F : Bool → Set\n\
              F false = Bool\n\
              F true = Nat\n\
              main : (b : Bool) → F b\n\
              main false = true\n\
              main true = %d + 1\n"
             max_int)
      in
      let entry = last checked in
      assert_eq ~expected:(Error Scalar.out_of_range)
        (Runtime.specialize checked ~entry ~argument:(Some false));
      assert_eq ~expected:(Error Scalar.out_of_range)
        (Runtime.prepare (Runtime.session checked) ~entry));
  it "should refuse an unsupported unselected arm before specialization"
    (fun () ->
      let checked =
        check
          "postulate unknown : Bool\n\
           main : Bool → Bool\n\
           main false = unknown\n\
           main true = true\n"
      in
      match
        Runtime.specialize checked ~entry:(last checked) ~argument:(Some true)
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "specialization concealed an unsupported arm")
