module Support = Nat_erased_support_test

let describe, assert_eq, require = Test.(describe, assert_eq, require)

let run () =
  describe "erased lowering state" @@ fun it ->
  let prepare, agree, main = Support.(prepare, agree, main) in
  it "should allocate and read arena cells in loops" (fun () ->
      let body =
        "data List : Set where\n\
        \  [] : List\n\
        \  _∷_ : N.Nat → List → List\n\
         build : List → N.Nat → List\n\
         build acc N.zero = acc\n\
         build acc (N.suc n) = build (n ∷ acc) n\n\
         total : N.Nat → List → N.Nat\n\
         total acc [] = acc\n\
         total acc (x ∷ xs) = total (N._+_ acc x) xs\n"
        ^ main "total 0 (build [] x)"
      in
      agree body [ 0; 1; 30; 100 ] [ Ok 0; Ok 0; Ok 435; Ok 4950 ];
      agree ~arena:1024 body [ 30; 100 ]
        [ Ok 435; Error (Scalar.Limit "natural arena exhausted") ]);
  it
    "should keep the first failure across consecutive arithmetic and allocation"
    (fun () ->
      let declarations =
        {|data Box : Set where
  box : N.Nat → Box

before : N.Nat → Box → N.Nat
before n (box m) = N._+_ n m

after : Box → N.Nat → N.Nat
after (box m) n = N._+_ m n
|}
      in
      let overflow = Error Scalar.out_of_range in
      let exhausted = Error (Scalar.Limit "natural arena exhausted") in
      let before = declarations ^ main "before (N.suc x) (box x)" in
      agree ~arena:16 before [ 0; max_int ] [ exhausted; overflow ];
      agree ~arena:32 before [ max_int; 0 ] [ overflow; Ok 1 ];
      agree ~arena:16
        (declarations ^ main "after (box x) (N.suc x)")
        [ 0; max_int ] [ exhausted; exhausted ];
      let loops =
        declarations
        ^ {|walk : N.Nat → N.Nat → N.Nat
walk a N.zero = a
walk a (N.suc k) = walk (before a (box 1)) k

pick : Bool → N.Nat → N.Nat
pick true a = walk a 1
pick false a = a
|}
      in
      agree ~arena:16
        (loops ^ main "walk (N.suc x) 1")
        [ 0; max_int ] [ exhausted; overflow ];
      agree ~arena:16
        (loops ^ main "pick (N._<_ 0 x) (N.suc x)")
        [ 0; 1; max_int ]
        [ Ok 1; exhausted; overflow ]);
  it "should divide with the checked helpers" (fun () ->
      agree
        (main "N._+_ (N.div-helper 0 6 x 6) (N.mod-helper 0 6 x 6)")
        [ 0; 20; 48 ] [ Ok 0; Ok 8; Ok 12 ]);
  it "should share the visit budget across inlined definitions" (fun () ->
      let aliases n =
        "a0 : N.Nat\na0 = 0\n"
        ^ String.concat ""
            (List.init n (fun i ->
                 Printf.sprintf "a%d : N.Nat\na%d = a%d\n" (i + 1) (i + 1) i))
        ^ main ("a" ^ string_of_int n)
      in
      require (Result.is_ok (prepare true (aliases 254))) "refused 254 aliases";
      assert_eq ~expected:(Error Scalar.visit_limit)
        (Result.map ignore (prepare true (aliases 255))))
