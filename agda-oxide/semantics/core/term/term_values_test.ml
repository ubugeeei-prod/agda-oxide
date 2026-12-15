let require, equal_string, assert_eq = Test.(require, equal_string, assert_eq)

let register it =
  it "should compare literals by kind and the visible bytes of text" (fun () ->
      let shared = "x猫" in
      let cases =
        [
          (Term.Nat 0, (0, 0, ""));
          (Term.Nat max_int, (0, max_int, ""));
          (Term.natural_add (Term.Nat max_int) (Term.Nat 1), (0, max_int, "a"));
          (Term.natural_add (Term.Nat max_int) (Term.Nat 2), (0, max_int, "b"));
          (Term.text "", (1, 0, ""));
          (Term.Text ("prefix", 6), (1, 0, ""));
          (Term.text "a", (1, 1, "a"));
          (Term.Text ("xa", 1), (1, 1, "a"));
          (Term.text "z", (1, 1, "z"));
          (Term.text "aa", (1, 2, "aa"));
          (Term.Text ("yzaa", 2), (1, 2, "aa"));
          (Term.text shared, (1, 4, "x猫"));
          (Term.Text (shared, 1), (1, 3, "猫"));
          (Term.Text ("猫猫", 3), (1, 3, "猫"));
          (Term.Text ("猫犬", 3), (1, 3, "犬"));
          (Term.text "x犬", (1, 4, "x犬"));
          (Term.Character 0x61, (2, 0x61, ""));
          (Term.Character 0x732b, (2, 0x732b, ""));
          (Term.Word { high = 0; low = 0 }, (3, 0, ""));
        ]
      in
      let sign order = Int.compare order 0 in
      List.iter
        (fun (left, left_key) ->
          List.iter
            (fun (right, right_key) ->
              let expected = Stdlib.compare left_key right_key in
              assert_eq ~expected:(sign expected)
                (sign (Term.compare_literals left right));
              assert_eq ~expected:(expected = 0)
                (Term.equal_literals left right))
            cases)
        cases);
  it "should order float denotations by optional unsigned bit pattern"
    (fun () ->
      let nan2 = Int64.float_of_bits 0xfff8_0000_0000_0001L in
      let cases =
        [
          Term.Float nan;
          Term.Float 0.;
          Term.Float 1.;
          Term.Float infinity;
          Term.Float (-0.);
          Term.Float (-1.);
          Term.Float neg_infinity;
        ]
      in
      assert_eq ~expected:0
        (Term.compare_literals (Term.Float nan) (Term.Float nan2));
      require
        (Term.equal_literals (Term.Float nan) (Term.Float nan2))
        "NaN payload leaked into equality";
      List.iteri
        (fun i left ->
          List.iteri
            (fun j right ->
              assert_eq ~expected:(Int.compare i j)
                (Int.compare (Term.compare_literals left right) 0);
              assert_eq ~expected:(i = j) (Term.equal_literals left right))
            cases)
        cases);
  it "should compare both limbs of unsigned words" (fun () ->
      let word high low = Term.Word { high; low } in
      let ascending =
        [
          word 0 0;
          word 0 0xffff_ffff;
          word 1 0;
          word 0x8000_0000 0;
          word 0xffff_ffff 0xffff_ffff;
        ]
      in
      List.iteri
        (fun i left ->
          List.iteri
            (fun j right ->
              assert_eq ~expected:(Int.compare i j)
                (Int.compare (Term.compare_literals left right) 0);
              assert_eq ~expected:(i = j) (Term.equal_literals left right))
            ascending)
        ascending;
      require
        (not (Term.equal_literals (word 0 0) (Term.Nat 0)))
        "a word and a natural shared a literal kind";
      require
        (Term.compare_literals (Term.Character 0) (word 0 0) < 0)
        "word order displaced character order");
  it "should order name literals by their globals after every other kind"
    (fun () ->
      assert_eq ~expected:(-1)
        (Int.compare
           (Term.compare_literals (Term.Name (Term.Defined_name 2))
              (Term.Name (Term.Defined_name 5)))
           0);
      require
        (Term.equal_literals (Term.Name (Term.Defined_name 3))
           (Term.Name (Term.Defined_name 3)))
        "equal names differed";
      require
        (not
           (Term.equal_literals (Term.Name (Term.Defined_name 3)) (Term.Nat 3)))
        "a name equalled a natural";
      require
        (Term.compare_literals (Term.Name (Term.Defined_name 0))
           (Term.Word { high = 0; low = 0 })
        > 0)
        "a name preceded a word";
      require
        (Term.compare_literals
           (Term.Text ("", 0))
           (Term.Name (Term.Defined_name 0))
        < 0)
        "a name preceded a string");
  it "should order a copied name by its stamp among the globals" (fun () ->
      (* A copy made when [before_global] globals existed sorts after the
         globals defined before it and before those defined after it. *)
      let copy ~stamp ~before_global =
        Term.Copied_name
          {
            target = 0;
            stamp;
            before_global;
            spelling = "x";
            erased = false;
            refixed = None;
          }
      in
      let sign left right = Int.compare (Term.compare_names left right) 0 in
      assert_eq ~expected:(-1)
        (sign (copy ~stamp:4 ~before_global:4) (copy ~stamp:7 ~before_global:7));
      assert_eq ~expected:1
        (sign (copy ~stamp:7 ~before_global:7) (copy ~stamp:4 ~before_global:4));
      assert_eq ~expected:(-1)
        (sign (Term.Defined_name 3) (copy ~stamp:5 ~before_global:4));
      assert_eq ~expected:1
        (sign (Term.Defined_name 4) (copy ~stamp:5 ~before_global:4));
      assert_eq ~expected:1
        (sign (copy ~stamp:5 ~before_global:4) (Term.Defined_name 3));
      assert_eq ~expected:(-1)
        (sign (copy ~stamp:5 ~before_global:4) (Term.Defined_name 4)));
  it "should order metavariable literals after names" (fun () ->
      require
        (Term.equal_literals (Term.Metavariable 1) (Term.Metavariable 1))
        "unequal metas";
      require
        (Term.compare_literals (Term.Metavariable 0) (Term.Metavariable 2) < 0)
        "metavariables out of order";
      require
        (Term.compare_literals (Term.Metavariable 0)
           (Term.Name (Term.Defined_name 9))
        > 0)
        "a meta preceded a name";
      require
        (Term.compare_literals (Term.Nat 9) (Term.Metavariable 0) < 0)
        "a meta preceded a natural");
  it "should extract the visible text at either end of a shared buffer"
    (fun () ->
      let bytes = "x猫" in
      equal_string ~expected:bytes (Term.text_contents bytes 0);
      equal_string ~expected:"猫" (Term.text_contents bytes 1);
      equal_string ~expected:"" (Term.text_contents bytes (String.length bytes)))
