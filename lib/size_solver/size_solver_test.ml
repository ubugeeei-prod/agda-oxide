let describe, assert_eq, require = Test.(describe, assert_eq, require)

let () =
  describe "size_solver" @@ fun it ->
  let le left right =
    { Size_solver.left; Size_solver.cmp = Size_solver.Le; Size_solver.right }
  in
  let lt left right =
    { Size_solver.left; Size_solver.cmp = Size_solver.Lt; Size_solver.right }
  in
  let i = Size_solver.Rigid (0, 0) and j = Size_solver.Rigid (1, 0) in
  it "should solve a metavariable to its least lower bound" (fun () ->
      (* i ≤ X, X ≤ ↑ i *)
      assert_eq
        ~expected:(Ok [ (7, Size_solver.Rigid (0, 0)) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le i (Size_solver.Flex (7, 0));
             le (Size_solver.Flex (7, 0)) (Size_solver.Rigid (0, 1));
           ]));
  it "should solve a metavariable through another one" (fun () ->
      (* j ≤ Y ≤ X: both become j. *)
      assert_eq
        ~expected:
          (Ok [ (1, Size_solver.Rigid (1, 0)); (2, Size_solver.Rigid (1, 0)) ])
        (Result.map (List.sort compare)
           (Size_solver.solve ~hypotheses:[]
              [
                le j (Size_solver.Flex (1, 0));
                le (Size_solver.Flex (1, 0)) (Size_solver.Flex (2, 0));
              ])));
  it "should take an upper bound when there is no lower bound" (fun () ->
      assert_eq
        ~expected:(Ok [ (3, Size_solver.Rigid (0, 0)) ])
        (Size_solver.solve ~hypotheses:[] [ le (Size_solver.Flex (3, 0)) i ]));
  it "should find a rigid below a strict upper bound in the hypotheses"
    (fun () ->
      (* j < i ⊢ ↑ X ≤ i gives X = j. *)
      assert_eq
        ~expected:(Ok [ (4, Size_solver.Rigid (1, 0)) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i ]
           [ le (Size_solver.Flex (4, 1)) i ]);
      (* Without such a hypothesis there is none. *)
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[] [ le (Size_solver.Flex (4, 1)) i ]))
        "↑ X ≤ i has no solution without a size below i");
  it "should reject constraints that the hypotheses do not imply" (fun () ->
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[]
              [ le (Size_solver.Rigid (0, 1)) i ]))
        "↑ i ≤ i";
      require
        (Result.is_ok
           (Size_solver.solve
              ~hypotheses:[ lt j i ]
              [ le (Size_solver.Rigid (1, 1)) i ]))
        "↑ j ≤ i";
      assert_eq
        ~expected:(Error "size constraint not consistent with size hypotheses")
        (Size_solver.solve ~hypotheses:[] [ le j i ]));
  it "should detect constraints that are contradictory on their own" (fun () ->
      require (not (Size_solver.consistent (le Size_solver.Infinity i))) "∞ ≤ i";
      require (Size_solver.consistent (le i Size_solver.Infinity)) "i ≤ ∞";
      require
        (not
           (Size_solver.consistent
              (lt Size_solver.Infinity Size_solver.Infinity)))
        "∞ < ∞ is refused";
      require
        (Size_solver.consistent (le Size_solver.Infinity Size_solver.Infinity))
        "∞ ≤ ∞");
  it "should solve a metavariable above ∞ to ∞" (fun () ->
      assert_eq
        ~expected:(Ok [ (5, Size_solver.Infinity) ])
        (Size_solver.solve ~hypotheses:[]
           [ le Size_solver.Infinity (Size_solver.Flex (5, 0)) ]));
  it "should leave an unbounded metavariable unsolved" (fun () ->
      assert_eq ~expected:(Ok [])
        (Size_solver.solve ~hypotheses:[]
           [ le (Size_solver.Flex (6, 0)) Size_solver.Infinity ]));
  it "should preserve residual constraints between trivial comparisons"
    (fun () ->
      let x = Size_solver.Flex (7, 0) in
      let constraints =
        [
          le (Size_solver.Const 1) x;
          le x Size_solver.Infinity;
          lt x (Size_solver.Const 3);
        ]
      in
      assert_eq
        ~expected:(Ok [ (7, Size_solver.Const 1) ])
        (Size_solver.solve ~hypotheses:[] constraints);
      assert_eq
        ~expected:(Error "size constraint not consistent with size hypotheses")
        (Size_solver.solve ~hypotheses:[]
           (constraints @ [ lt (Size_solver.Const 0) (Size_solver.Const 0) ])));
  it "should report an exhausted budget apart from a failure" (fun () ->
      match
        Size_solver.solve ~budget:3
          ~hypotheses:[ lt j i ]
          [
            le i (Size_solver.Flex (1, 0));
            le (Size_solver.Flex (1, 0)) (Size_solver.Flex (2, 0));
          ]
      with
      | exception Size_solver.Resource_exhausted -> ()
      | _ -> Test.fail "expected Resource_exhausted");
  let k = Size_solver.Rigid (2, 0) in
  it
    "should take the least upper bound of lower bounds relative to the \
     hypotheses" (fun () ->
      (* j < i and k < i: the least common bound of j and k is i. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 0)) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i; lt k i ]
           [ le j (Size_solver.Flex (1, 0)); le k (Size_solver.Flex (1, 0)) ]);
      (* Without a common bound there is none. *)
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[]
              [ le j (Size_solver.Flex (1, 0)); le k (Size_solver.Flex (1, 0)) ]))
        "j and k have no least upper bound";
      (* A constant above a variable needs a common successor too. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 1)) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Const 1) (Size_solver.Flex (1, 0));
             le i (Size_solver.Flex (1, 0));
           ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 1)) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Rigid (0, 1)) (Size_solver.Flex (1, 0));
             le (Size_solver.Const 1) (Size_solver.Flex (1, 0));
           ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 2)) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Rigid (0, 2)) (Size_solver.Flex (1, 0));
             le i (Size_solver.Flex (1, 0));
           ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 2) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Const 2) (Size_solver.Flex (1, 0));
             le (Size_solver.Const 1) (Size_solver.Flex (1, 0));
           ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Infinity) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le i (Size_solver.Flex (1, 0));
             le Size_solver.Infinity (Size_solver.Flex (1, 0));
           ]));
  it "should take the greatest lower bound of upper bounds" (fun () ->
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 0)) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Flex (1, 0)) i;
             le (Size_solver.Flex (1, 0)) (Size_solver.Rigid (0, 1));
           ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 0) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Flex (1, 0)) (Size_solver.Const 0);
             le (Size_solver.Flex (1, 0)) i;
           ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 0) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Flex (1, 0)) i;
             le (Size_solver.Flex (1, 0)) (Size_solver.Const 0);
           ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 1) ])
        (Size_solver.solve ~hypotheses:[]
           [
             le (Size_solver.Flex (1, 0)) (Size_solver.Const 1);
             le (Size_solver.Flex (1, 0)) (Size_solver.Const 2);
           ]);
      (* Two unrelated variables have only zero below both, which is no
         solution upstream accepts. *)
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[]
              [ le (Size_solver.Flex (1, 0)) j; le (Size_solver.Flex (1, 0)) k ]))
        "j and k have no greatest lower bound";
      (* k < j: k is the greatest size below both. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (2, 0)) ])
        (Size_solver.solve
           ~hypotheses:[ lt k j ]
           [ le (Size_solver.Flex (1, 0)) j; le (Size_solver.Flex (1, 0)) k ]));
  it "should find the nearest rigid below a strict bound" (fun () ->
      (* k < j < i ⊢ ↑ X ≤ i gives the nearest, j. *)
      assert_eq
        ~expected:(Ok [ (4, Size_solver.Rigid (1, 0)) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i; lt k j ]
           [ le (Size_solver.Flex (4, 1)) i ]);
      (* ↑ ↑ X ≤ i reaches k. *)
      assert_eq
        ~expected:(Ok [ (4, Size_solver.Rigid (2, 0)) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i; lt k j ]
           [ le (Size_solver.Flex (4, 2)) i ]);
      (* A constant is enough if it is the only predecessor. *)
      assert_eq
        ~expected:(Ok [ (4, Size_solver.Const 1) ])
        (Size_solver.solve
           ~hypotheses:[ lt (Size_solver.Const 1) i ]
           [ le (Size_solver.Flex (4, 1)) i ]);
      (* Among several predecessors, the solver prefers a rigid to zero. *)
      assert_eq
        ~expected:(Ok [ (4, j) ])
        (Size_solver.solve
           ~hypotheses:[ lt (Size_solver.Const 1) i; lt j i ]
           [ le (Size_solver.Flex (4, 1)) i ]));
  it "should reject negative cycles and inconsistent constraints" (fun () ->
      require
        (Result.is_error
           (Size_solver.solve
              ~hypotheses:[ lt i j; lt j i ]
              [ le i (Size_solver.Flex (1, 0)) ]))
        "hypotheses with a cycle";
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[]
              [ le (Size_solver.Flex (1, 1)) (Size_solver.Flex (1, 0)) ]))
        "X + 1 ≤ X";
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[] [ le Size_solver.Infinity i ]))
        "∞ ≤ i";
      require
        (Result.is_error
           (Size_solver.solve
              ~hypotheses:[ lt (Size_solver.Rigid (0, 1)) i ]
              []))
        "a contradictory hypothesis");
  it "should lose one size per strict edge when composing a cycle" (fun () ->
      (* Labels.compose-sound in size_solver.agda: X < Y and Y < Z give
         X + 2 ≤ Z, so Z ≤ X + 1 closes a negative loop and Z ≤ X + 2 does
         not. *)
      let x = Size_solver.Flex (0, 0) and y = Size_solver.Flex (1, 0) in
      let z = Size_solver.Flex (2, 0) in
      let cycle offset =
        [ lt x y; lt y z; le z (Size_solver.Flex (0, offset)) ]
      in
      require
        (Result.is_error (Size_solver.solve ~hypotheses:[] (cycle 1)))
        "Z ≤ X + 1";
      require
        (Result.is_ok (Size_solver.solve ~hypotheses:[] (cycle 2)))
        "Z ≤ X + 2");
  it "should simplify every form of constraint as upstream does" (fun () ->
      let x = Size_solver.Flex (1, 0) and y = Size_solver.Flex (2, 0) in
      List.iter
        (fun (c, expected) -> assert_eq ~expected (Size_solver.consistent c))
        [
          (lt (Size_solver.Const 0) Size_solver.Infinity, true);
          (lt i Size_solver.Infinity, true);
          (lt x Size_solver.Infinity, true);
          (le (Size_solver.Const 1) (Size_solver.Const 2), true);
          (le (Size_solver.Const 2) (Size_solver.Const 1), false);
          (le Size_solver.Infinity (Size_solver.Const 1), false);
          (le (Size_solver.Rigid (0, 1)) (Size_solver.Const 2), true);
          (lt (Size_solver.Rigid (0, 2)) (Size_solver.Const 2), false);
          (le (Size_solver.Flex (1, 1)) (Size_solver.Const 2), true);
          (lt (Size_solver.Flex (1, 2)) (Size_solver.Const 2), false);
          (le Size_solver.Infinity i, false);
          (le (Size_solver.Const 0) i, true);
          (le (Size_solver.Const 1) i, true);
          (lt (Size_solver.Rigid (0, 1)) i, false);
          (le j i, true);
          (le (Size_solver.Flex (1, 2)) (Size_solver.Rigid (0, 1)), true);
          (le x (Size_solver.Rigid (0, 1)), true);
          (le Size_solver.Infinity x, true);
          (lt Size_solver.Infinity x, false);
          (le (Size_solver.Const 0) x, true);
          (le (Size_solver.Const 3) x, true);
          (le (Size_solver.Rigid (0, 1)) x, true);
          (le i (Size_solver.Flex (1, 2)), true);
          (le (Size_solver.Flex (2, 1)) x, true);
          (le y (Size_solver.Flex (1, 1)), true);
        ];
      (* A flexible variable below ∞ strictly must be finite, which leaves
         it unsolved. *)
      assert_eq ~expected:(Ok [])
        (Size_solver.solve ~hypotheses:[] [ lt x Size_solver.Infinity ]));
  let x = Size_solver.Flex (1, 0) and y = Size_solver.Flex (2, 0) in
  it "should read a strict bound as the non-strict bound below it" (fun () ->
      (* X < 3 gives X ≤ 2. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 2) ])
        (Size_solver.solve ~hypotheses:[] [ lt x (Size_solver.Const 3) ]);
      (* X < i needs a size below i. *)
      require
        (Result.is_error (Size_solver.solve ~hypotheses:[] [ lt x i ]))
        "X < i without a size below i";
      assert_eq
        ~expected:(Ok [ (1, j) ])
        (Size_solver.solve ~hypotheses:[ lt j i ] [ lt x i ]);
      (* i < 3 holds only under a hypothesis that bounds i. *)
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[] [ lt i (Size_solver.Const 3) ]))
        "i < 3 without a hypothesis";
      assert_eq ~expected:(Ok [])
        (Size_solver.solve
           ~hypotheses:[ le i (Size_solver.Const 2) ]
           [ lt i (Size_solver.Const 3) ]));
  it "should derive a strict constraint from a non-strict hypothesis" (fun () ->
      (* j ≤ i ⊢ j < i + 1. *)
      assert_eq ~expected:(Ok [])
        (Size_solver.solve
           ~hypotheses:[ le j i ]
           [ lt j (Size_solver.Rigid (0, 1)) ]);
      require
        (Result.is_error (Size_solver.solve ~hypotheses:[ le j i ] [ lt j i ]))
        "j ≤ i does not give j < i");
  it "should keep the stronger of two hypotheses between the same sizes"
    (fun () ->
      (* j < i and j ≤ i: j < i survives, so ↑ X ≤ i still gives j. *)
      assert_eq
        ~expected:(Ok [ (1, j) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i; le j i ]
           [ le (Size_solver.Flex (1, 1)) i ]));
  it "should reject a solution that relates rigids the hypotheses do not"
    (fun () ->
      (* i ≤ X ≤ j forces i ≤ j. *)
      require
        (Result.is_error (Size_solver.solve ~hypotheses:[] [ le i x; le x j ]))
        "i ≤ X ≤ j without i ≤ j";
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve ~hypotheses:[ le i j ] [ le i x; le x j ]));
  it "should bound a variable below by zero through another variable" (fun () ->
      (* 2 ≤ Y ≤ X + 3 leaves only X ≥ 0. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 0); (2, Size_solver.Const 2) ])
        (Result.map (List.sort compare)
           (Size_solver.solve ~hypotheses:[]
              [ le (Size_solver.Const 2) y; le y (Size_solver.Flex (1, 3)) ]));
      (* 2 ≤ Y < X + 4 likewise. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 0); (2, Size_solver.Const 2) ])
        (Result.map (List.sort compare)
           (Size_solver.solve ~hypotheses:[]
              [ le (Size_solver.Const 2) y; lt y (Size_solver.Flex (1, 4)) ])));
  let h = Size_solver.Rigid (3, 0) in
  it "should find a least upper bound through zero and through constants"
    (fun () ->
      (* j ≤ 0 ⊢ 1 ≤ X, j ≤ X gives 1. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 1) ])
        (Size_solver.solve
           ~hypotheses:[ le j (Size_solver.Const 0) ]
           [ le (Size_solver.Const 1) x; le j x ]);
      (* j, k ≤ 0: their bound is 0, and with i it is i. *)
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve
           ~hypotheses:
             [ le j (Size_solver.Const 0); le k (Size_solver.Const 0) ]
           [ le i x; le j x; le k x ]);
      (* j, k ≤ 1: their bound is 1, and with i it is i + 1. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 1)) ])
        (Size_solver.solve
           ~hypotheses:
             [ le j (Size_solver.Const 1); le k (Size_solver.Const 1) ]
           [ le i x; le j x; le k x ]);
      (* j, k ≤ 0 and 2 ≤ X: the bound is 2. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 2) ])
        (Size_solver.solve
           ~hypotheses:
             [ le j (Size_solver.Const 0); le k (Size_solver.Const 0) ]
           [ le j x; le k x; le (Size_solver.Const 2) x ]));
  it "should combine bounds with ∞, constants, and one rigid" (fun () ->
      let x = Size_solver.Flex (1, 0) in
      (* ∞ is above every upper bound and below no lower bound. *)
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve ~hypotheses:[] [ le x Size_solver.Infinity; le x i ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Infinity) ])
        (Size_solver.solve ~hypotheses:[] [ le i x; le Size_solver.Infinity x ]);
      (* Offsets of the same rigid: the least upper and greatest lower. *)
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve ~hypotheses:[]
           [ le x (Size_solver.Rigid (0, 1)); le x i ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 1)) ])
        (Size_solver.solve ~hypotheses:[]
           [ le i x; le (Size_solver.Rigid (0, 1)) x ]);
      (* A rigid is at least zero, so it is above a smaller constant. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 2)) ])
        (Size_solver.solve ~hypotheses:[]
           [ le (Size_solver.Const 1) x; le (Size_solver.Rigid (0, 2)) x ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 2)) ])
        (Size_solver.solve ~hypotheses:[]
           [ le (Size_solver.Rigid (0, 2)) x; le (Size_solver.Const 1) x ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 1) ])
        (Size_solver.solve ~hypotheses:[]
           [ le x (Size_solver.Const 1); le x (Size_solver.Rigid (0, 2)) ]);
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 1) ])
        (Size_solver.solve ~hypotheses:[]
           [ le x (Size_solver.Rigid (0, 2)); le x (Size_solver.Const 1) ]));
  it "should pick the least of several common upper bounds" (fun () ->
      (* j, k < i < h: i is below h, so i is the least. *)
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i; lt k i; lt i h ]
           [ le j x; le k x ]));
  it "should pick the greatest of several common lower bounds" (fun () ->
      (* h < j, j ≤ i and j ≤ k: j is above h, so j is the greatest. *)
      assert_eq
        ~expected:(Ok [ (1, j) ])
        (Size_solver.solve
           ~hypotheses:[ le j i; le j k; lt h j ]
           [ le x i; le x k ]));
  it "should stop at the first pair of lower bounds without a bound" (fun () ->
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[] [ le i x; le j x; le k x ]))
        "i, j and k have no least upper bound");
  it "should combine a computed bound with a bound on the same size" (fun () ->
      (* j, k ≤ i: their least upper bound i meets the lower bound i. *)
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve
           ~hypotheses:[ le j i; le k i ]
           [ le k x; le j x; le i x ]);
      (* i ≤ j, k: their greatest lower bound i meets the upper bound i. *)
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve
           ~hypotheses:[ le i j; le i k ]
           [ le x i; le x j; le x k ]));
  it "should keep an unsolved variable while solving another" (fun () ->
      assert_eq
        ~expected:(Ok [ (1, i) ])
        (Size_solver.solve ~hypotheses:[] [ lt y Size_solver.Infinity; le i x ]));
  let sorted result = Result.map (List.sort compare) result in
  it "should move offsets across each kind of constraint exactly" (fun () ->
      (* ↑ X ≤ 3: X ≤ 2. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 2) ])
        (Size_solver.solve ~hypotheses:[]
           [ le (Size_solver.Flex (1, 1)) (Size_solver.Const 3) ]);
      (* 3 ≤ ↑ X: 2 ≤ X. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 2) ])
        (Size_solver.solve ~hypotheses:[]
           [ le (Size_solver.Const 3) (Size_solver.Flex (1, 1)) ]);
      (* ↑ X ≤ ↑³ i: X ≤ ↑² i. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 2)) ])
        (Size_solver.solve ~hypotheses:[]
           [ le (Size_solver.Flex (1, 1)) (Size_solver.Rigid (0, 3)) ]);
      (* j < i ⊢ ↑² X ≤ ↑ i: ↑ X ≤ i, so X is j. *)
      assert_eq
        ~expected:(Ok [ (1, j) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i ]
           [ le (Size_solver.Flex (1, 2)) (Size_solver.Rigid (0, 1)) ]);
      (* ↑³ i ≤ ↑ X: ↑² i ≤ X. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Rigid (0, 2)) ])
        (Size_solver.solve ~hypotheses:[]
           [ le (Size_solver.Rigid (0, 3)) (Size_solver.Flex (1, 1)) ]);
      (* 3 ≤ Y and ↑ Y ≤ ↑² X: 2 ≤ X. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 2); (2, Size_solver.Const 3) ])
        (sorted
           (Size_solver.solve ~hypotheses:[]
              [
                le (Size_solver.Const 3) y;
                le (Size_solver.Flex (2, 1)) (Size_solver.Flex (1, 2));
              ]));
      (* 3 ≤ Y and ↑³ Y ≤ ↑ X: 5 ≤ X. *)
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 5); (2, Size_solver.Const 3) ])
        (sorted
           (Size_solver.solve ~hypotheses:[]
              [
                le (Size_solver.Const 3) y;
                le (Size_solver.Flex (2, 3)) (Size_solver.Flex (1, 1));
              ])));
  it "should require constants below a rigid to follow from the hypotheses"
    (fun () ->
      (* i ≤ 2 ⊢ ↑ i ≤ 2 needs i ≤ 1. *)
      require
        (Result.is_error
           (Size_solver.solve
              ~hypotheses:[ le i (Size_solver.Const 2) ]
              [ le (Size_solver.Rigid (0, 1)) (Size_solver.Const 2) ]))
        "↑ i ≤ 2 from i ≤ 2";
      assert_eq ~expected:(Ok [])
        (Size_solver.solve
           ~hypotheses:[ le i (Size_solver.Const 1) ]
           [ le (Size_solver.Rigid (0, 1)) (Size_solver.Const 2) ]);
      (* 1 ≤ X ≤ i makes 1 ≤ i, which only a size below i implies. *)
      require
        (Result.is_error
           (Size_solver.solve ~hypotheses:[]
              [ le (Size_solver.Const 1) x; le x i ]))
        "1 ≤ i without a size below i";
      assert_eq
        ~expected:(Ok [ (1, Size_solver.Const 1) ])
        (Size_solver.solve
           ~hypotheses:[ lt j i ]
           [ le (Size_solver.Const 1) x; le x i ]))
