let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, set, add, datatype, complete =
  Eval_fixture_test.(cells, set, add, datatype, complete)

let install, function_, naturals, normal, booleans =
  Eval_fixture_test.(install, function_, naturals, normal, booleans)

let text_primitive, strict_call, exhausts_steps =
  Eval_fixture_test.(text_primitive, strict_call, exhausts_steps)

let register it =
  it "should wait for strict inputs and retain subsequent applications"
    (fun () ->
      let st = Term.create () in
      let nat, zero, _, _ = naturals st in
      let force =
        add st "primForce" set (Term.Primitive (Term.Strict Term.Force))
      in
      let identity = Term.Lam (Term.explicit "n", Term.Var 0) in
      let neutral = strict_call force (Term.Var 0) identity in
      let rigid_value = Term.VRigid (0, []) in
      let stuck = Eval.eval st (cells [ rigid_value ]) neutral in
      (match stuck with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:Term.rigid blocker
      | _ -> fail "strict application reduced on a neutral input");
      require (Eval.quote st 1 stuck = neutral) "a stuck application changed";
      let meta = Term.fresh_meta st in
      let waiting =
        Eval.eval st [] (strict_call force (Term.Meta meta) identity)
      in
      (match waiting with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "strict application did not remember its blocker");
      let before = Term.remaining_steps st in
      require
        (Eval.force st waiting == waiting)
        "the unresolved input was retried";
      equal_int ~expected:before (Term.remaining_steps st);
      st.Term.metas.(meta).Term.solution <- Some (Term.VCon (zero, []));
      require
        (Eval.quote st 0 waiting = Term.Con zero)
        "the solved input did not resume";
      let opaque = add st "opaque" (Term.Def nat) Term.Axiom in
      (match Eval.eval st [] (strict_call force (Term.Def opaque) identity) with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:Term.rigid blocker
      | _ -> fail "strict application reduced on an opaque input");
      require
        (Eval.quote st 0
           (Eval.eval st [] (strict_call force (Term.Def nat) identity))
        = Term.Def nat)
        "a datatype head did not reduce";
      let constant =
        Term.Lam (Term.explicit "x", Term.Lam (Term.explicit "y", Term.Var 1))
      in
      let overapplied =
        Term.App (strict_call force (Term.Con zero) constant, Term.Def nat)
      in
      require
        (Eval.quote st 0 (Eval.eval st [] overapplied) = Term.Con zero)
        "strict application discarded a later argument";
      let lemma =
        add st "primForceLemma" set
          (Term.Primitive (Term.Strict (Term.Force_lemma zero)))
      in
      require
        (Eval.quote st 0
           (Eval.eval st [] (strict_call lemma (Term.Con zero) identity))
        = Term.Con zero)
        "the lemma did not use its stored constructor";
      let st = Term.create ~max_steps:0 () in
      let force =
        add st "primForce" set (Term.Primitive (Term.Strict Term.Force))
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Eval.eval st [] (strict_call force set identity))));
  it "should classify characters at the ASCII and Latin-1 boundaries" (fun () ->
      let st = Term.create () in
      let _, true_, false_ = booleans st in
      Term.bind_boolean st ~value:true true_;
      Term.bind_boolean st ~value:false false_;
      let check property name ~yes ~no =
        let primitive = text_primitive st name (Term.Char_property property) in
        let expect constructor scalar =
          assert_eq ~expected:(Term.Con constructor)
            (normal st (Term.App (primitive, Term.Lit (Term.Character scalar))))
        in
        List.iter (expect true_) yes;
        List.iter (expect false_) no
      in
      check Term.Digit "primIsDigit" ~yes:[ 0x30; 0x39 ]
        ~no:[ 0x2f; 0x3a; 0x661 ];
      check Term.Hex_digit "primIsHexDigit"
        ~yes:[ 0x30; 0x39; 0x41; 0x46; 0x61; 0x66 ]
        ~no:[ 0x2f; 0x3a; 0x40; 0x47; 0x60; 0x67; 0x661 ];
      check Term.Ascii "primIsAscii" ~yes:[ 0x7f ] ~no:[ 0x80 ];
      check Term.Latin1 "primIsLatin1" ~yes:[ 0xff ] ~no:[ 0x100 ]);
  it "should count strict evaluation against the depth budget" (fun () ->
      let run max_depth =
        let st = Term.create ~max_depth () in
        let nat, zero, _, _ = naturals st in
        let lemma =
          add st "primForceLemma" set
            (Term.Primitive (Term.Strict (Term.Force_lemma zero)))
        in
        Eval.eval st []
          (strict_call lemma (Term.Con zero)
             (Term.Lam (Term.explicit "n", Term.Def nat)))
      in
      raises ~expected:"depth budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Depth -> true | _ -> false)
        (fun () -> ignore (run 0));
      match run 1 with
      | Term.VCon (_, []) -> ()
      | _ -> fail "the strict lemma did not run within its depth budget");
  it "should wrap natural character codes and replace surrogates" (fun () ->
      let st = Term.create () in
      let char = text_primitive st "primNatToChar" Term.Nat_to_char in
      List.iter
        (fun (code, scalar) ->
          assert_eq ~expected:(Term.Lit (Term.Character scalar))
            (normal st (Term.App (char, Term.Lit (Term.Nat code)))))
        [
          (0xd7ff, 0xd7ff);
          (0xd800, 0xfffd);
          (0xdfff, 0xfffd);
          (0xe000, 0xe000);
          (0x10ffff, 0x10ffff);
          (0x110000, 0);
          (0x11d800, 0xfffd);
        ]);
  it "should quote single characters at UTF-8 width and escape boundaries"
    (fun () ->
      let st = Term.create () in
      let show = text_primitive st "primShowChar" Term.Show_char in
      List.iter
        (fun (scalar, quoted) ->
          assert_eq
            ~expected:(Term.Lit (Term.text quoted))
            (normal st (Term.App (show, Term.Lit (Term.Character scalar)))))
        [
          (0, "'\\NUL'");
          (0x20, "' '");
          (0x7e, "'~'");
          (0x7f, "'\\DEL'");
          (0x80, "'\\128'");
          (0x07ff, "'\u{07ff}'");
          (0x0800, "'\u{0800}'");
          (0xfffd, "'�'");
          (0x10000, "'\u{10000}'");
        ]);
  it "should quote string suffixes and delimit ambiguous escapes" (fun () ->
      let st = Term.create () in
      let show = text_primitive st "primShowString" Term.Show_string in
      List.iter
        (fun (bytes, start, quoted) ->
          assert_eq
            ~expected:(Term.Lit (Term.text quoted))
            (normal st (Term.App (show, Term.Lit (Term.Text (bytes, start))))))
        [
          ("", 0, "\"\"");
          ("xx plain猫😀", 2, "\" plain猫😀\"");
          ( "xx pre\"mid\\post\x7fa\000z",
            2,
            "\" pre\\\"mid\\\\post\\DELa\\NULz\"" );
          ("\014H\014I", 0, "\"\\SO\\&H\\SOI\"");
          ("\x7f1", 0, "\"\\DEL1\"");
          ( "\u{0080}0\u{0080}:\u{2028}9\u{2028}/\u{2028}",
            0,
            "\"\\128\\&0\\128:\\8232\\&9\\8232/\\8232\"" );
        ]);
  it "should charge for string escapes and quotation marks" (fun () ->
      let show steps =
        let st = Term.create ~max_steps:steps () in
        let show = text_primitive st "primShowString" Term.Show_string in
        normal st (Term.App (show, Term.Lit (Term.text "\t")))
      in
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (show 4));
      assert_eq ~expected:(Term.Lit (Term.text "\"\\t\"")) (show 5));
  it "should convert a string suffix to ordered Unicode scalars and back"
    (fun () ->
      let st = Term.create () in
      let nil = add st "nil" set Term.Axiom
      and cons = add st "cons" set Term.Axiom in
      let to_list =
        text_primitive st "primStringToList"
          (Term.String_to_list { Term.nil; Term.cons })
      in
      let from_list =
        text_primitive st "primStringFromList"
          (Term.String_from_list { Term.nil; Term.cons })
      in
      let suffix = "a\u{0080}\u{0800}\u{10000}z" in
      let characters =
        List.fold_right
          (fun scalar tail ->
            Term.App
              (Term.App (Term.Con cons, Term.Lit (Term.Character scalar)), tail))
          [ 0x61; 0x80; 0x0800; 0x10000; 0x7a ]
          (Term.Con nil)
      in
      assert_eq ~expected:(Term.Con nil)
        (normal st (Term.App (to_list, Term.Lit (Term.text ""))));
      assert_eq ~expected:characters
        (normal st
           (Term.App (to_list, Term.Lit (Term.Text ("xx" ^ suffix, 2)))));
      assert_eq
        ~expected:(Term.Lit (Term.text suffix))
        (normal st (Term.App (from_list, characters))));
  it "should wait on the first nonliteral argument of a binary text operation"
    (fun () ->
      let st = Term.create () in
      let meta = Term.fresh_meta st in
      let x, y = (Term.Var 0, Term.Meta meta) in
      let check operation literal =
        let f = text_primitive st "binary" operation in
        let expect left right expected =
          let term = Term.App (Term.App (f, left), right) in
          match Eval.eval st (cells [ Term.VRigid (0, []) ]) term with
          | Term.VBlocked (_, _, blocker) as value ->
              equal_int ~expected blocker;
              assert_eq ~expected:term (Eval.quote st 1 value)
          | _ -> fail "binary primitive reduced without both literals"
        in
        expect x y Term.rigid;
        expect y x meta;
        expect (Term.Lit literal) y meta
      in
      check Term.String_append (Term.text "");
      check Term.String_equal (Term.text "a");
      check Term.Char_equal (Term.Character 97));
  it "should concatenate and compare strings using only their visible bytes"
    (fun () ->
      let st = Term.create () in
      let _, true_, false_ = booleans st in
      Term.bind_boolean st ~value:true true_;
      Term.bind_boolean st ~value:false false_;
      let append = text_primitive st "primStringAppend" Term.String_append in
      let equal = text_primitive st "primStringEquality" Term.String_equal in
      let call primitive left right =
        normal st
          (Term.App (Term.App (primitive, Term.Lit left), Term.Lit right))
      in
      let left = Term.Text ("xx猫", 2) and right = Term.Text ("y😀", 1) in
      assert_eq ~expected:(Term.Lit (Term.text "猫😀")) (call append left right);
      assert_eq
        ~expected:(Term.Lit (Term.text "猫😀"))
        (call append (Term.text "猫") (Term.text "😀"));
      assert_eq ~expected:(Term.Con true_)
        (call equal left (Term.Text ("z猫", 1)));
      assert_eq ~expected:(Term.Con false_) (call equal left (Term.text "犬"));
      assert_eq ~expected:(Term.Con false_) (call equal left (Term.text "猫x"));
      let bytes = "x猫" in
      assert_eq ~expected:(Term.Con true_)
        (call equal (Term.Text (bytes, 1)) (Term.Text (bytes, 1)));
      assert_eq ~expected:(Term.Con false_)
        (call equal (Term.Text (bytes, 0)) (Term.Text (bytes, 1))));
  it "should charge append for copied bytes and equality for inspected bytes"
    (fun () ->
      let call ~steps operation left right =
        let st = Term.create ~max_steps:steps () in
        let _, true_, false_ = booleans st in
        Term.bind_boolean st ~value:true true_;
        Term.bind_boolean st ~value:false false_;
        let primitive = text_primitive st "string operation" operation in
        ( true_,
          normal st
            (Term.App (Term.App (primitive, Term.Lit left), Term.Lit right)) )
      in
      let append ~steps left right =
        snd (call ~steps Term.String_append left right)
      in
      let cat = Term.text "猫" and tail = Term.Text ("xc", 1) in
      assert_eq ~expected:(Term.Lit (Term.text "c猫")) (append ~steps:5 tail cat);
      assert_eq ~expected:(Term.Lit (Term.text "猫c")) (append ~steps:5 cat tail);
      exhausts_steps (fun () -> ignore (append ~steps:4 tail cat));
      assert_eq ~expected:(Term.Lit tail) (append ~steps:1 (Term.text "") tail);
      assert_eq ~expected:(Term.Lit tail) (append ~steps:1 tail (Term.text ""));
      let same_suffix = Term.Text ("x猫", 1) in
      let true_, actual =
        call ~steps:1 Term.String_equal same_suffix same_suffix
      in
      assert_eq ~expected:(Term.Con true_) actual;
      let separate = Term.Text ("yz猫", 2) in
      let true_, actual =
        call ~steps:4 Term.String_equal same_suffix separate
      in
      assert_eq ~expected:(Term.Con true_) actual;
      exhausts_steps (fun () ->
          ignore (call ~steps:3 Term.String_equal same_suffix separate)));
  it "should show positive and negative integers at the machine limit"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let int = add st "Int" set (datatype ()) in
      let constructor name ordinal =
        add st name
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def int))
          (Term.Constructor
             {
               Term.datatype = int;
               Term.ordinal;
               Term.parameters = 0;
               Term.fields = 1;
               Term.index_fields = None;
             })
      in
      let positive = constructor "pos" 0
      and negative = constructor "negsuc" 1 in
      complete st int [| positive; negative |] [||];
      let show =
        text_primitive st "primShowInteger"
          (Term.Show_int { positive; negative })
      in
      let call constructor magnitude =
        Term.App (show, Term.App (Term.Con constructor, magnitude))
      in
      List.iter
        (fun (constructor, magnitude, expected) ->
          assert_eq
            ~expected:(Term.Lit (Term.text expected))
            (normal st (call constructor (Term.Lit (Term.Nat magnitude)))))
        [
          (positive, 0, "0");
          (positive, max_int, string_of_int max_int);
          (negative, 0, "-1");
          (negative, 2, "-3");
          (negative, max_int, string_of_int min_int);
        ];
      let meta = Term.fresh_meta st in
      let awaiting = Eval.eval st [] (call negative (Term.Meta meta)) in
      (match awaiting with
      | Term.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "the integer did not wait for its magnitude");
      st.Term.metas.(meta).Term.solution <- Some (Term.VLit (Term.Nat 3));
      assert_eq ~expected:(Term.VLit (Term.text "-4")) (Eval.force st awaiting));
  it "should dispatch text literal cases by their visible length and bytes"
    (fun () ->
      let st = Term.create () in
      let nat, _, _, _ = naturals st in
      let string =
        add st "String" set (Term.Primitive (Term.Text_type Term.String_type))
      in
      let match_ =
        add st "classify"
          (Term.Pi (Term.explicit "input", Term.Def string, Term.Def nat))
          (function_ ())
      in
      let branch n = Term.Body (Term.Lit (Term.Nat n)) in
      install st match_
        (Term.Bind
           (Term.Split_literal
              {
                slot = 0;
                cases =
                  [:
                    (Term.text "z", branch 1);
                    (Term.text "aa", branch 2);
                    (Term.text "猫", branch 3);
                  :];
                fallback = branch 0;
              }));
      List.iter
        (fun (literal, expected) ->
          assert_eq ~expected:(Term.Lit (Term.Nat expected))
            (normal st (Term.App (Term.Def match_, Term.Lit literal))))
        [
          (Term.text "", 0);
          (Term.Text ("x猫z", 4), 1);
          (Term.Text ("preaa", 3), 2);
          (Term.text "ab", 0);
          (Term.Text ("xx猫", 2), 3);
          (Term.text "犬", 0);
          (Term.text "猫a", 0);
        ]);
  it "should find every present natural literal case at every table size"
    (fun () ->
      (* Conformance with `table-complete` and `search-sound` in eval.agda:
         each present literal selects its own branch and each absent one
         falls back, for tables whose search takes every midpoint shape. *)
      for size = 0 to 17 do
        let st = Term.create () in
        let nat, _, _, _ = naturals st in
        let match_ =
          add st "classify"
            (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
            (function_ ())
        in
        install st match_
          (Term.Bind
             (Term.Split_literal
                {
                  slot = 0;
                  cases =
                    Iarray.of_list
                      (List.init size (fun index ->
                           ( Term.Nat (2 * index),
                             Term.Body (Term.Lit (Term.Nat (index + 1))) )));
                  fallback = Term.Body (Term.Lit (Term.Nat 0));
                }));
        for literal = 0 to (2 * size) + 1 do
          let expected =
            if literal mod 2 = 0 && literal < 2 * size then (literal / 2) + 1
            else 0
          in
          assert_eq ~expected:(Term.Lit (Term.Nat expected))
            (normal st
               (Term.App (Term.Def match_, Term.Lit (Term.Nat literal))))
        done
      done);
  it "should charge text pattern matching at the long comparison boundary"
    (fun () ->
      let run ~steps ~input ~pattern =
        let st = Term.create ~max_steps:steps () in
        let nat, _, _, _ = naturals st in
        let string =
          add st "String" set (Term.Primitive (Term.Text_type Term.String_type))
        in
        let match_ =
          add st "matches"
            (Term.Pi (Term.explicit "input", Term.Def string, Term.Def nat))
            (function_ ())
        in
        install st match_
          (Term.Bind
             (Term.Split_literal
                {
                  slot = 0;
                  cases = [: (pattern, Term.Body (Term.Lit (Term.Nat 1))) :];
                  fallback = Term.Body (Term.Lit (Term.Nat 0));
                }));
        normal st (Term.App (Term.Def match_, Term.Lit input))
      in
      let sample prefix count =
        Term.Text (prefix ^ String.make count 'a', String.length prefix)
      in
      let same ~steps count =
        run ~steps ~input:(sample "left" count) ~pattern:(sample "r" count)
      in
      let exhaust count steps =
        raises ~expected:"step budget"
          ~matches:(function
            | Term.Resource_exhausted Term.Steps -> true | _ -> false)
          (fun () -> ignore (same ~steps count))
      in
      assert_eq ~expected:(Term.Lit (Term.Nat 1)) (same ~steps:2 63);
      assert_eq ~expected:(Term.Lit (Term.Nat 1)) (same ~steps:3 64);
      assert_eq ~expected:(Term.Lit (Term.Nat 1)) (same ~steps:4 128);
      exhaust 64 2;
      exhaust 128 3;
      assert_eq ~expected:(Term.Lit (Term.Nat 0))
        (run ~steps:2 ~input:(sample "left" 64) ~pattern:(sample "r" 65)));
  it
    "should dispatch the last of many literal cases within a logarithmic budget"
    (fun () ->
      let st = Term.create ~max_steps:9 () in
      let nat, _, _, _ = naturals st in
      let match_ =
        add st "lookup"
          (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
          (function_ ())
      in
      let cases =
        Iarray.init 256 (fun n ->
            (Term.Nat n, Term.Body (Term.Lit (Term.Nat (n + 1)))))
      in
      install st match_
        (Term.Bind
           (Term.Split_literal
              { slot = 0; cases; fallback = Term.Body (Term.Lit (Term.Nat 0)) }));
      assert_eq ~expected:(Term.Lit (Term.Nat 256))
        (normal st (Term.App (Term.Def match_, Term.Lit (Term.Nat 255)))));
  it "should expose a rigid list tail beyond an unknown character" (fun () ->
      let st = Term.create () in
      let nil = add st "nil" set Term.Axiom
      and cons = add st "cons" set Term.Axiom in
      let from_list =
        add st "primStringFromList" set
          (Term.Primitive
             (Term.Text_operation
                (Term.String_from_list { Term.nil; Term.cons })))
      in
      let head = Term.fresh_meta st in
      let prepend tail =
        Term.VCon
          ( cons,
            [
              { Term.operand_raw = tail };
              { Term.operand_raw = Term.VFlex (head, []) };
            ] )
      in
      let check expected tail =
        let input = prepend (prepend tail) in
        assert_eq
          ~expected:
            (Term.VBlocked
               (from_list, [ Term.EApp { Term.operand_raw = input } ], expected))
          (Eval.apply st (Term.VDef (from_list, [])) input)
      in
      let pending = add st "pending" set (function_ ()) in
      check Term.rigid (Term.VRigid (0, []));
      check Term.rigid (Term.VBlocked (pending, [], Term.rigid));
      check head (Term.VBlocked (pending, [], Term.undefined pending));
      check head (Term.VFlex (Term.fresh_meta st, []));
      check head (Term.VCon (nil, []));
      let rec repeat n xs = if n = 0 then xs else repeat (n - 1) (prepend xs) in
      st.Term.fuel <- 10;
      exhausts_steps (fun () ->
          check Term.rigid (repeat 16 (Term.VRigid (0, [])))));
  it "should retry list-to-string conversion after a blocked tail or head"
    (fun () ->
      let st = Term.create () in
      let nil = add st "nil" set Term.Axiom
      and cons = add st "cons" set Term.Axiom in
      let from_list =
        add st "primStringFromList" set
          (Term.Primitive
             (Term.Text_operation
                (Term.String_from_list { Term.nil; Term.cons })))
      in
      let head = Term.fresh_meta st and tail = Term.fresh_meta st in
      let input =
        Term.App (Term.App (Term.Con cons, Term.Meta head), Term.Meta tail)
      in
      let blocked = Eval.eval st [] (Term.App (Term.Def from_list, input)) in
      let blocker = function Term.VBlocked (_, _, meta) -> meta | _ -> -1 in
      equal_int ~expected:head (blocker blocked);
      st.Term.metas.(head).Term.solution <-
        Some (Term.VLit (Term.Character 0x1f600));
      let blocked = Eval.force st blocked in
      equal_int ~expected:tail (blocker blocked);
      st.metas.(tail).Term.solution <- Some (Term.VCon (nil, []));
      assert_eq ~expected:(Term.VLit (Term.text "😀")) (Eval.force st blocked));
  it "should charge for constructing the character list" (fun () ->
      let run steps =
        let st = Term.create ~max_steps:steps () in
        let nil = add st "nil" set Term.Axiom
        and cons = add st "cons" set Term.Axiom in
        let to_list =
          text_primitive st "primStringToList"
            (Term.String_to_list { Term.nil; Term.cons })
        in
        let expected =
          Term.App
            ( Term.App (Term.Con cons, Term.Lit (Term.Character 0x41)),
              Term.Con nil )
        in
        assert_eq ~expected
          (normal st (Term.App (to_list, Term.Lit (Term.text "A"))))
      in
      exhausts_steps (fun () -> run 17);
      run 18);
  it "should charge for decoding a list into a string" (fun () ->
      let run steps =
        let st = Term.create ~max_steps:steps () in
        let nil = add st "nil" set Term.Axiom
        and cons = add st "cons" set Term.Axiom in
        let from_list =
          text_primitive st "primStringFromList"
            (Term.String_from_list { Term.nil; Term.cons })
        in
        let input =
          Term.App
            ( Term.App (Term.Con cons, Term.Lit (Term.Character 0x1f600)),
              Term.Con nil )
        in
        normal st (Term.App (from_list, input))
      in
      exhausts_steps (fun () -> ignore (run 6));
      assert_eq ~expected:(Term.Lit (Term.text "😀")) (run 7));
  it "should share string tails until half the backing bytes are consumed"
    (fun () ->
      let st = Term.create () in
      let nothing = add st "nothing" set Term.Axiom in
      let just = add st "just" set Term.Axiom
      and pair = add st "pair" set Term.Axiom in
      let split =
        add st "primStringUncons" set
          (Term.Primitive
             (Term.Text_operation
                (Term.String_uncons { Term.nothing; Term.just; Term.pair })))
      in
      let input = "a猫bcdef" in
      let next value =
        match Eval.apply st (Term.VDef (split, [])) value with
        | Term.VCon
            (outer, [ { Term.operand_raw = Term.VCon (inner, [ tail; _ ]) } ])
          when outer = just && inner = pair ->
            let tail = Eval.force_operand st tail in
            tail
        | _ -> fail "expected a character and a suffix"
      in
      let tail = next (Term.VLit (Term.text input)) in
      (match tail with
      | Term.VLit (Term.Text (bytes, start)) ->
          require (bytes == input) "the suffix did not share the backing bytes";
          equal_int ~expected:1 start
      | _ -> fail "expected a string literal");
      let short = next (next tail) in
      assert_eq ~expected:(Term.VLit (Term.text "cdef")) short;
      assert_eq
        ~expected:(Term.VLit (Term.text "b"))
        (next (Term.VLit (Term.text "ab"))))
