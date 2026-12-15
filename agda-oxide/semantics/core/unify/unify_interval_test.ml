let require, equal_int, raises, fail, assert_eq =
  Test.(require, equal_int, raises, fail, assert_eq)

let cells, variable = Unify_fixture_test.(cells, variable)
let pair = Unify_fixture_test.pair
let interval = Unify_fixture_test.interval

let register it =
  it "should reduce the endpoints of interval operations as upstream does"
    (fun () ->
      let st = Term.create () in
      let zero, one, meet, join, negate = interval st in
      let i = variable 0 in
      assert_eq ~expected:one (negate zero);
      assert_eq ~expected:zero (meet i zero);
      assert_eq ~expected:i (meet one i);
      assert_eq ~expected:one (join i one);
      assert_eq ~expected:i (negate (negate i));
      assert_eq
        ~expected:(join (negate i) (negate (variable 1)))
        (negate (meet i (variable 1))));
  it "should equate interval expressions by the De Morgan laws" (fun () ->
      let st = Term.create () in
      let zero, _, meet, join, negate = interval st in
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let equal left right =
        assert_eq ~expected:true (Unify.convertible st 3 left right);
        assert_eq ~expected:true (Unify.convertible st 3 right left)
      in
      equal (join zero i) i;
      equal (negate (join i j)) (meet (negate i) (negate j));
      equal (meet i j) (meet j i);
      equal (meet i (join i j)) i;
      equal (join i (meet i j)) i;
      equal (meet i (join j k)) (join (meet i j) (meet i k));
      equal (join (meet i (negate i)) i) i);
  it "should keep the interval a De Morgan algebra rather than a Boolean one"
    (fun () ->
      let st = Term.create () in
      let zero, one, meet, join, negate = interval st in
      let i = variable 0 and j = variable 1 in
      let different left right =
        assert_eq ~expected:false (Unify.convertible st 2 left right);
        assert_eq ~expected:false (Unify.convertible st 2 right left)
      in
      different zero one;
      different (join i (negate i)) one;
      different (meet i (negate i)) zero;
      different i (negate i);
      different (meet i j) i;
      different (join i j) (meet i j);
      different i zero);
  it "should equate interval expressions exactly when the De Morgan model does"
    (fun () ->
      (* [IntervalConversion] in unify.agda (decision 0498): two expressions
         are equal in the free De Morgan algebra exactly when they agree
         under every valuation in its four-element algebra, here pairs of
         booleans ordered componentwise with ~(x, y) = (not y, not x). Every
         expression of depth at most two over i0, i1, i, and j is compared
         with one representative of each class of agreeing expressions. *)
      let st = Term.create () in
      let zero, one, meet, join, negate = interval st in
      let elements =
        [ (false, false); (true, false); (false, true); (true, true) ]
      in
      let valuations =
        List.concat_map (fun x -> List.map (fun y -> (x, y)) elements) elements
      in
      let leaf term value = (term, List.map value valuations) in
      let atoms =
        [
          leaf zero (fun _ -> (false, false));
          leaf one (fun _ -> (true, true));
          leaf (variable 0) fst;
          leaf (variable 1) snd;
        ]
      in
      let binary operation value (left, lefts) (right, rights) =
        (operation left right, List.map2 value lefts rights)
      in
      let grow terms =
        terms
        @ List.map
            (fun (term, values) ->
              (negate term, List.map (fun (x, y) -> (not y, not x)) values))
            terms
        @ List.concat_map
            (fun left ->
              List.concat_map
                (fun right ->
                  [
                    binary meet
                      (fun (a, b) (c, d) -> (a && c, b && d))
                      left right;
                    binary join
                      (fun (a, b) (c, d) -> (a || c, b || d))
                      left right;
                  ])
                terms)
            terms
      in
      let terms = grow (grow atoms) in
      let classes = Hashtbl.create 64 in
      List.iter
        (fun (term, values) ->
          if not (Hashtbl.mem classes values) then
            Hashtbl.add classes values term)
        terms;
      let representatives =
        Hashtbl.fold (fun _ term acc -> term :: acc) classes []
      in
      List.iter
        (fun (term, values) ->
          let representative = Hashtbl.find classes values in
          List.iter
            (fun other ->
              assert_eq ~expected:(other == representative)
                (Unify.convertible st 2 term other))
            representatives)
        terms);
  it "should enumerate ordered products without dropping repeated literals"
    (fun () ->
      let st = Term.create () in
      let _, _, meet, join, negate = interval st in
      let i = variable 0 and j = variable 1 and k = variable 2 in
      let part = meet (join i j) (join (negate i) k) in
      let clauses =
        [
          [ (i, true); (i, false) ];
          [ (i, true); (k, true) ];
          [ (j, true); (i, false) ];
          [ (j, true); (k, true) ];
        ]
      in
      assert_eq ~expected:(clauses @ clauses)
        (Unify.interval_form st (join part part));
      assert_eq
        ~expected:
          (Some
             [
               [ (2, true); (0, true) ];
               [ (0, false); (1, true) ];
               [ (2, true); (1, true) ];
             ])
        (Unify.face_maps st part);
      assert_eq
        ~expected:[ [ (i, false); (j, false) ]; [ (i, false); (k, false) ] ]
        (Unify.interval_form st (negate (join i (meet j k)))));
  it "should index consistent faces without changing sparse assignment order"
    (fun () ->
      let st = Term.create () in
      let slots = [ 3; 70000; 5; 0; 90000; 2; 4; 1; 7 ] in
      let clause = List.map (fun i -> (variable i, i land 1 = 0)) slots in
      let assignment clause = Unify.face_assignment st Fun.id clause in
      let expected = Some (List.rev_map (fun i -> (i, i land 1 = 0)) slots) in
      assert_eq ~expected (assignment (clause @ clause));
      List.iter
        (fun i ->
          assert_eq ~expected:None
            (assignment (clause @ [ (variable i, i land 1 <> 0) ])))
        [ 3; 90000 ];
      let _, _, meet, _, negate = interval st in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let face =
        List.fold_left
          (fun a i -> meet a (variable i))
          (meet (variable 0) (negate (variable 0)))
          slots
      in
      assert_eq ~expected:(Some []) (Unify.face_maps st face);
      assert_eq ~expected:None (Unify.face_maps st (meet face hole)));
  it "should agree with literal conversion for dense, sparse and mixed clauses"
    (fun () ->
      let st = Term.create () in
      let atom i = (variable i, i land 1 = 0) in
      let cases =
        List.init 24 (fun i -> [ atom 0; atom (i + 1); atom (i + 1) ])
      in
      let flip = List.map (fun (x, p) -> (x, not p)) in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let long = List.init 24 atom in
      let forms =
        [
          cases;
          List.rev_map List.rev cases;
          [] :: cases;
          [ long ];
          [ flip long ];
          [ long; long ];
          [ atom 0 :: long ];
          [ atom 70000 :: long ];
          [ flip long; long ];
          [ (hole, true) :: long ];
          [ long @ [ (hole, true) ] ];
          List.map (fun c -> atom 70000 :: c) cases;
          List.map (fun c -> atom 0 :: flip c) cases;
        ]
      in
      List.iter
        (fun l ->
          List.iter
            (fun r ->
              let expected = Unify.general_below st 90001 l r in
              assert_eq ~expected (Unify.interval_below st 90001 l r))
            forms)
        forms);
  it "should keep the cost of long meets, joins and sparse matches bounded"
    (fun () ->
      let st = Term.create ~max_steps:250000 () in
      let _, _, meet, join, _ = interval st in
      let n = 2048 in
      let xs = List.init n variable in
      let chain f = function
        | [] -> fail "empty chain"
        | x :: xs -> List.fold_left f x xs
      in
      List.iter
        (fun f ->
          let a = chain f xs and b = chain f (List.rev xs) in
          let before = Gc.allocated_bytes () in
          assert_eq ~expected:true (Unify.convertible st n a b);
          require
            (Gc.allocated_bytes () -. before < 8_000_000.)
            "copied an interval prefix on each operation")
        [ meet; join ];
      let pairs = List.map (fun x -> [ (variable 0, true); (x, false) ]) xs in
      assert_eq ~expected:true
        (Unify.interval_below st n pairs (List.rev_map List.rev pairs));
      assert_eq ~expected:false
        (Unify.interval_below st n pairs (List.tl pairs)));
  it "should exhaust the step budget during exponential distribution" (fun () ->
      let st = Term.create () in
      let _, _, meet, join, _ = interval st in
      let pair = join (variable 0) (variable 1) in
      let large = List.fold_left meet pair (List.init 16 (fun _ -> pair)) in
      st.Term.fuel <- 4096;
      raises ~expected:"step budget"
        ~matches:(function
          | Term.Resource_exhausted Term.Steps -> true | _ -> false)
        (fun () -> ignore (Unify.interval_form st large));
      equal_int ~expected:0 st.fuel);
  it "should wait when an interval expression waits for a metavariable"
    (fun () ->
      let st = Term.create () in
      let _, _, meet, _, _ = interval st in
      let hole = Term.VFlex (Term.fresh_meta st, []) in
      let i = variable 0 and j = variable 1 in
      assert_eq ~expected:Unify.Waits
        (Unify.probe_equate st 2 (meet hole i) (meet i j)));
  it "should preserve endpoint lookup order in an indexed face environment"
    (fun () ->
      let names =
        { Term.zero = 7; Term.one = 8; Term.min = 9; Term.max = 10 }
      in
      let check level map =
        let expected =
          List.init level (fun i ->
              let j = level - 1 - i in
              match List.assoc_opt j map with
              | Some true -> Term.VDef (names.Term.one, [])
              | Some false -> Term.VDef (names.zero, [])
              | None -> variable j)
        in
        assert_eq ~expected:(cells expected)
          (Unify.face_environment names level map)
      in
      let map = List.init 512 (fun i -> (i, i land 1 = 0)) in
      check 0 map;
      check 1024 map;
      check 30 ((2, false) :: (-1, false) :: (4, false) :: map);
      check 12 (List.take 7 map);
      check 12 (List.take 8 map))
