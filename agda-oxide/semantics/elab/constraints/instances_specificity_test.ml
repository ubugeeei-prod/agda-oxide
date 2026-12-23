let assert_eq, equal_int = Test.(assert_eq, equal_int)
let accepts, rejects = Source_cases.(accepts, rejects)
let classes = Instances_class_sources_test.classes

let overlap pragmas =
  classes
  ^ {|
postulate
  C : Set → Set → Set
  instance
    CIa : {a : Set} → C ℕ a
    CaI : {a : Set} → C a ℕ
|}
  ^ pragmas ^ {|
pick : C ℕ ℕ
pick = it
|}

let register it =
  it "should resolve overlap only as the overlap pragmas allow" (fun () ->
      rejects (overlap "") "Resolve instance argument";
      rejects (overlap "{-# OVERLAPS CIa CaI #-}\n") "Resolve instance argument";
      accepts (overlap "{-# OVERLAPS CIa #-}\n{-# INCOHERENT CaI #-}\n");
      let general =
        classes
        ^ {|
postulate
  D : Set → Set
  instance
    anything : {a : Set} → D a
    numbers : D ℕ
|}
      in
      rejects (general ^ "pick : D ℕ\npick = it\n") "Resolve instance argument";
      accepts
        (general ^ "{-# OVERLAPPABLE anything #-}\npick : D ℕ\npick = it\n"));
  it "should depend on the order as the overlap insertion model does" (fun () ->
      (* [OverlapExamples] in instances.agda (decision 0502): the overlap
         relation is not transitive here, and pinned Agda 2.8.0 accepts
         five declaration orders but reports the sixth ambiguous. *)
      let declare candidates =
        classes ^ "postulate\n  D : Set → Set\n  instance\n"
        ^ String.concat "" candidates
        ^ "{-# OVERLAPS middle #-}\npick : D (D ℕ)\npick = it\n"
      in
      let most = "    most : D (D ℕ)\n" in
      let middle = "    middle : {a : Set} → D (D a)\n" in
      let anything = "    anything : {a : Set} → D a\n" in
      List.iter
        (fun order -> accepts (declare order))
        [
          [ most; middle; anything ];
          [ most; anything; middle ];
          [ middle; most; anything ];
          [ middle; anything; most ];
          [ anything; middle; most ];
        ];
      rejects (declare [ anything; most; middle ]) "Resolve instance argument");
  it "should resolve every small overlap relation as the insertion model does"
    (fun () ->
      (* [OverlapInsertion.resolve] in instances.agda (decision 0502),
         transcribed clause by clause. The relations range over every
         irreflexive and asymmetric overlap relation and every overlapping
         flag on up to five candidates, so every declaration order of
         those candidates is covered too. *)
      let model ~overlaps ~overlapping candidates =
        let retire keep older (items, guards) =
          if keep then (items, guards) else (items, older :: guards)
        in
        let dropped stop guards newer olds =
          if stop then (olds, guards)
          else
            (List.filter (fun x -> not (overlaps newer x)) olds, newer :: guards)
        in
        let rec insert_new guards newer = function
          | [] -> ([ newer ], guards)
          | older :: olds ->
              let rest () = insert_new guards newer olds in
              if overlaps newer older then
                retire
                  ((not (overlapping newer)) && overlapping older)
                  older (rest ())
              else if overlaps older newer then
                dropped
                  (overlapping older || not (overlapping newer))
                  guards newer (older :: olds)
              else
                let items, guards = rest () in
                (older :: items, guards)
        in
        let insert newer (items, guards) =
          if List.exists (fun g -> overlaps g newer) guards then (items, guards)
          else insert_new guards newer items
        in
        fst (List.fold_right insert candidates ([], []))
      in
      let ticks = ref 0 in
      let cases = ref 0 in
      for size = 1 to 5 do
        let candidates = List.init size Fun.id in
        let pairs =
          List.concat_map
            (fun i ->
              List.filter_map
                (fun j -> if i < j then Some (i, j) else None)
                candidates)
            candidates
        in
        let relations = List.fold_left (fun count _ -> count * 3) 1 pairs in
        for relation = 0 to relations - 1 do
          let table = Array.make_matrix size size false in
          ignore
            (List.fold_left
               (fun code (i, j) ->
                 (match code mod 3 with
                 | 1 -> table.(i).(j) <- true
                 | 2 -> table.(j).(i) <- true
                 | _ -> ());
                 code / 3)
               relation pairs);
          let overlaps newer older = table.(newer).(older) in
          for flags = 0 to (1 lsl size) - 1 do
            let overlapping c = flags land (1 lsl c) <> 0 in
            incr cases;
            assert_eq
              ~expected:(model ~overlaps ~overlapping candidates)
              (Instances.insert_overlapping ~overlaps ~overlapping
                 ~tick:(fun () -> incr ticks)
                 candidates)
          done
        done
      done;
      equal_int ~expected:1_901_462 !cases;
      equal_int ~expected:9_495_170 !ticks)
