let describe, assert_eq = Test.(describe, assert_eq)

module Nat_jit = Nat_jit_support_test.Nat_jit

let run () =
  describe "natural records" @@ fun it ->
  let prepare, main, both, count, exhausted =
    Nat_jit_support_test.(prepare, main, both, count, exhausted)
  in
  it "should lower small records to tuples of words" (fun () ->
      let prelude =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
record Pair : Set where
  constructor _,_
  field
    fst : N.Nat
    snd : N.Nat
open Pair public using (fst; snd)
record Tagged : Set where
  constructor tag
  field
    flag : Bool
    pair : Pair
open Tagged public using (flag; pair)
origin : Pair
origin = 0 , 0
divmod : N.Nat → Pair
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9
swap : Pair → Pair
swap (a , b) = b , a
-- Both arms return a record.
order : N.Nat → Pair
order N.zero = origin
order (N.suc k) = swap (divmod (N.suc k))
pick : Bool → Pair → Pair → Pair
pick true p q = p
pick false p q = q
classify : N.Nat → Tagged
classify n = tag (N._<_ n 50) (pick (N._<_ n 50) (n , 1) (swap (divmod n)))
sum : N.Nat → N.Nat
sum N.zero = 0
sum (N.suc k) = N._+_ (snd (divmod k)) (sum k)
|}
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                match Nat_jit.call code n with
                | Ok v when v = reference n -> ()
                | Ok v ->
                    Test.failf "%s at %d (size %d): %d <> %d" body n
                      (Nat_jit.code_size code) v (reference n)
                | Error _ -> Test.failf "%s at %d: error" body n
              done))
        [
          ( main "N._+_ (fst (swap (divmod x))) (N._*_ (snd (divmod x)) 100)",
            fun n -> n mod 10 * 101 );
          ( main "N._+_ (fst (order x)) (N._*_ (snd (order x)) 1000)",
            fun n -> if n = 0 then 0 else (n mod 10) + (n / 10 * 1000) );
          ( main
              "N._+_ (fst (pair (classify x))) (N._*_ (snd (pair (classify \
               x))) 1000)",
            fun n -> if n < 50 then n + 1000 else (n mod 10) + (n / 10 * 1000)
          );
          ( main "sum x",
            fun n ->
              let t = ref 0 in
              for k = 0 to n - 1 do
                t := !t + (k mod 10)
              done;
              !t );
        ];
      (* Loops carry record arguments as words (decision 1324). *)
      let fibonacci n =
        let rec go a b k = if k = 0 then a else go b (a + b) (k - 1) in
        go 0 1 n
      in
      List.iter
        (fun (body, reference, limit) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to limit do
                match Nat_jit.call code n with
                | Ok v when v = reference n -> ()
                | Ok v ->
                    Test.failf "%s at %d (size %d): %d <> %d" body n
                      (Nat_jit.code_size code) v (reference n)
                | Error _ ->
                    Test.failf "%s at %d (size %d): error" body n
                      (Nat_jit.code_size code)
              done))
        [
          ( "fib : Pair → N.Nat → N.Nat\n\
             fib (a , b) N.zero = a\n\
             fib (a , b) (N.suc n) = fib (b , N._+_ a b) n\n"
            ^ main "fib (0 , 1) x",
            fibonacci,
            89 );
          (* A nested record with a Boolean word, rebuilt every iteration. *)
          ( "flip : Bool → Bool\n\
             flip true = false\n\
             flip false = true\n\
             weight : Bool → N.Nat\n\
             weight true = 1000\n\
             weight false = 0\n\
             walk : Tagged → N.Nat → N.Nat\n\
             walk (tag f p) N.zero = N._+_ (fst p) (weight f)\n\
             walk (tag f p) (N.suc n) = walk (tag (flip f) (swap p)) n\n"
            ^ main "walk (tag true (x , 7)) x",
            (fun n -> if n mod 2 = 0 then n + 1000 else 7),
            300 );
          (* A tail loop returning a record from either of two base cases. *)
          ( "settle : N.Nat → N.Nat → Pair\n\
             settle a N.zero = a , 0\n\
             settle a (N.suc N.zero) = 0 , a\n\
             settle a (N.suc (N.suc n)) = settle (N.suc a) n\n"
            ^ main "N._+_ (fst (settle 0 x)) (N._*_ (snd (settle 0 x)) 1000)",
            (fun n -> if n mod 2 = 0 then n / 2 else n / 2 * 1000),
            300 );
          (* A nested record result with a Boolean word. *)
          ( "flip : Bool → Bool\n\
             flip true = false\n\
             flip false = true\n\
             parity : Bool → N.Nat → N.Nat → Tagged\n\
             parity b a N.zero = tag b (a , N.suc a)\n\
             parity b a (N.suc n) = parity (flip b) (N.suc a) n\n\
             bonus : Bool → N.Nat\n\
             bonus true = 1000\n\
             bonus false = 0\n"
            ^ main
                "N._+_ (bonus (flag (parity true 0 x))) (snd (pair (parity \
                 true 0 x)))",
            (fun n -> (if n mod 2 = 0 then 1000 else 0) + n + 1),
            300 );
          (* A fixed record parameter in a primitive recursion. *)
          ( "scaled : Pair → N.Nat → N.Nat\n\
             scaled p N.zero = snd p\n\
             scaled p (N.suc k) = N._+_ (fst p) (scaled p k)\n"
            ^ main "scaled (3 , x) x",
            (fun n -> n + (3 * n)),
            300 );
        ];
      both
        (prelude
       ^ "walk : N.Nat → Pair\n\
          walk N.zero = 7 , 11\n\
          walk (N.suc n) = swap (walk n)\n" ^ main "fst (walk x)")
        (fun code ->
          assert_eq
            ~expected:(Ok [| 7; 11; 7; 11; 7 |])
            (Nat_jit.batch code [| 0; 1; 2; 4095; 4096 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097)));
  let pair =
    {|record Pair : Set where
  constructor mk
  field
    lo hi : N.Nat

encode : Pair → N.Nat
encode p = N._+_ (N._*_ 10 (Pair.lo p)) (Pair.hi p)
|}
  in
  it "should keep a nested Boolean and both previous words in a fold" (fun () ->
      both
        (pair
       ^ {|import Agda.Builtin.Bool as B
record State : Set where
  constructor tagged
  field
    flip : B.Bool
    item : Pair

advance : State → State
advance (tagged B.true (mk a b)) = tagged B.false (mk b (N.suc a))
advance (tagged B.false (mk a b)) = tagged B.true (mk b a)

step : N.Nat → State
step N.zero = tagged B.true (mk 0 3)
step (N.suc k) = advance (step k)
|}
        ^ main "encode (State.item (step x))")
        (fun code ->
          for n = 0 to 120 do
            let expected =
              if n mod 2 = 0 then (10 * (n / 2)) + 3 else 31 + (n / 2)
            in
            assert_eq ~expected:(Ok expected) (Nat_jit.call code n)
          done));
  it "should preserve the seed and step budgets of a guarded record fold"
    (fun () ->
      both
        (pair ^ count
       ^ {|walk : N.Nat → Pair
walk N.zero = mk (count 1) 7
walk (N.suc k) = mk (Pair.hi (walk k)) (Pair.lo (walk k))

main : N.Nat → N.Nat
main N.zero = 99
main (N.suc k) = encode (walk k)
|}
        )
        (fun code ->
          assert_eq
            ~expected:(Ok [| 71; 99; 17; 71 |])
            (Nat_jit.batch code [| 4096; 0; 1; 2 |]);
          assert_eq ~expected:exhausted (Nat_jit.call code 4097);
          assert_eq ~expected:(Ok 99) (Nat_jit.call code 0)));
  it "should skip a failing record seed only when the caller skips the fold"
    (fun () ->
      both
        (pair
        ^ Printf.sprintf
            {|walk : N.Nat → Pair
walk N.zero = mk 5 (N.suc %d)
walk (N.suc k) = mk (Pair.hi (walk k)) 1

main : N.Nat → N.Nat
main N.zero = 19
main (N.suc k) = Pair.lo (walk k)
|}
            max_int)
        (fun code ->
          assert_eq ~expected:(Ok 19) (Nat_jit.call code 0);
          List.iter
            (fun n ->
              assert_eq ~expected:(Error Scalar.out_of_range)
                (Nat_jit.call code n))
            [ 1; 2; 3 ]));
  it "should reject a rolling pair of record answers" (fun () ->
      match
        prepare true
          (pair
         ^ {|walk : N.Nat → Pair
walk N.zero = mk 1 2
walk (N.suc N.zero) = mk 3 4
walk (N.suc (N.suc k)) = mk (Pair.lo (walk k)) (Pair.hi (walk (N.suc k)))
|}
         ^ main "encode (walk x)")
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "compiled a two-seed record fold");
  it "should substitute record parameters in Σ and products" (fun () ->
      let prelude =
        {|open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Bool using (Bool; true; false)
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
divmod : N.Nat → Σ N.Nat (λ _ → N.Nat)
divmod n = N.div-helper 0 9 n 9 , N.mod-helper 0 9 n 9
walk : N.Nat → N.Nat × (N.Nat × Bool) → N.Nat × (N.Nat × Bool)
walk N.zero p = p
walk (N.suc n) (a , (b , c)) = walk n (b , (N.suc a , c))
bonus : Bool → N.Nat
bonus true = 1000000
bonus false = 0
|}
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          ( main "N._+_ (fst (divmod x)) (N._*_ (snd (divmod x)) 1000)",
            fun n -> (n / 10) + (n mod 10 * 1000) );
          ( main
              "N._+_ (fst (walk x (0 , (7 , true)))) (N._+_ (N._*_ (fst (snd \
               (walk x (0 , (7 , true))))) 1000) (bonus (snd (snd (walk x (0 , \
               (7 , true)))))))",
            fun n ->
              let a = ref 0 and b = ref 7 in
              for _ = 1 to n do
                let next = !b in
                b := !a + 1;
                a := next
              done;
              !a + (!b * 1000) + 1000000 );
        ];
      (* A second field whose type depends on the first is still a word,
         a natural or a Boolean, so the pair is two words. *)
      both
        (prelude
       ^ "T : N.Nat → Set\n\
          T N.zero = N.Nat\n\
          T (N.suc _) = Bool\n\
          pack : N.Nat → Σ N.Nat T\n\
          pack N.zero = 0 , 1\n\
          pack (N.suc n) = N.suc n , true\n" ^ main "fst (pack x)")
        (fun code ->
          assert_eq ~expected:(Ok [| 0; 3 |]) (Nat_jit.batch code [| 0; 3 |])));
  it "should split on a Boolean inside a primitive recursion" (fun () ->
      let prelude =
        "open import Agda.Builtin.Bool using (Bool; true; false)\n"
      in
      List.iter
        (fun (body, reference) ->
          both (prelude ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          (* The step splits on the fixed Boolean. *)
          ( "f : Bool → N.Nat → N.Nat\n\
             f b N.zero = 0\n\
             f true (N.suc k) = N._+_ (N.suc k) (f true k)\n\
             f false (N.suc k) = N._+_ 2 (f false k)\n"
            ^ main "N._+_ (f true x) (N._*_ (f false x) 1000000)",
            fun n -> (n * (n + 1) / 2) + (2 * n * 1000000) );
          (* The seed splits as well. *)
          ( "g : Bool → N.Nat → N.Nat\n\
             g true N.zero = 7\n\
             g false N.zero = 9\n\
             g true (N.suc k) = N.suc (g true k)\n\
             g false (N.suc k) = N._+_ 3 (g false k)\n"
            ^ main "N._+_ (g true x) (N._*_ (g false x) 100000)",
            fun n -> 7 + n + ((9 + (3 * n)) * 100000) );
        ];
      (* A recursive call passing the other constructor changes the
         parameter, which the fold does not support. *)
      match
        prepare true
          (prelude
         ^ "h : Bool → N.Nat → N.Nat\n\
            h b N.zero = 0\n\
            h true (N.suc k) = N.suc (h false k)\n\
            h false (N.suc k) = h true k\n" ^ main "h true x")
      with
      | Error (Scalar.Unsupported_entry _) -> ()
      | _ -> Test.fail "compiled a changing Boolean parameter")
