let describe, assert_eq, require = Test.(describe, assert_eq, require)

module Nat_jit = Nat_jit_support_test.Nat_jit

let run () =
  describe "natural signatures" @@ fun it ->
  let check, prepare, main, both =
    Nat_jit_support_test.(check, prepare, main, both)
  in
  it "should pass a placeholder for an irrelevant instance argument" (fun () ->
      (* The standard library's NonZero, _/_ and _%_, transcribed. *)
      let body =
        {|data ⊥ : Set where
record ⊤ : Set where
  constructor tt
data Bool : Set where
  false true : Bool
T : Bool → Set
T true = ⊤
T false = ⊥
positive : N.Nat → Bool
positive N.zero = false
positive (N.suc _) = true
record NonZero (n : N.Nat) : Set where
  field nonZero : T (positive n)
instance
  nonZero : {n : N.Nat} → NonZero (N.suc n)
  nonZero = record { nonZero = tt }
_/_ : (dividend divisor : N.Nat) → .{{_ : NonZero divisor}} → N.Nat
m / N.suc n = N.div-helper 0 n m n
_%_ : (dividend divisor : N.Nat) → .{{_ : NonZero divisor}} → N.Nat
m % N.suc n = N.mod-helper 0 n m n
|}
        ^ main "N._+_ (N._*_ (x / 10) 100) (x % N.suc (x % 7))"
      in
      both body (fun code ->
          for n = 0 to 500 do
            assert_eq
              ~expected:(Ok ((n / 10 * 100) + (n mod ((n mod 7) + 1))))
              (Nat_jit.call code n)
          done));
  it "should skip irrelevant arguments of recursive helpers" (fun () ->
      let unit = "record ⊤ : Set where\n  constructor tt\n" in
      List.iter
        (fun (body, reference) ->
          both (unit ^ body) (fun code ->
              for n = 0 to 300 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          (* A tail call passing a new irrelevant term. *)
          ( "count : N.Nat → .⊤ → N.Nat → N.Nat\n\
             count a _ N.zero = a\n\
             count a p (N.suc n) = count (N.suc a) tt n\n" ^ main "count 0 tt x",
            Fun.id );
          (* Primitive recursion passing the bound irrelevant variable. *)
          ( "sum : .⊤ → N.Nat → N.Nat\n\
             sum _ N.zero = 0\n\
             sum p (N.suc k) = N._+_ (N.suc k) (sum p k)\n" ^ main "sum tt x",
            fun n -> n * (n + 1) / 2 );
          (* An advancing parameter beside an irrelevant one. *)
          ( "series : N.Nat → .⊤ → N.Nat → N.Nat\n\
             series a _ N.zero = a\n\
             series a p (N.suc k) = N._+_ a (series (N._+_ a 3) tt k)\n"
            ^ main "series 2 tt x",
            fun n -> (2 * (n + 1)) + (3 * n * (n + 1) / 2) );
          (* Two preceding answers with an irrelevant argument first. *)
          ( "fib : .⊤ → N.Nat → N.Nat\n\
             fib _ N.zero = 0\n\
             fib _ (N.suc N.zero) = 1\n\
             fib p (N.suc (N.suc n)) = N._+_ (fib p (N.suc n)) (fib tt n)\n"
            ^ main "fib tt (N._-_ x 210)",
            fun n ->
              let rec go a b k = if k = 0 then a else go b (a + b) (k - 1) in
              go 0 1 (max 0 (n - 210)) );
        ]);
  it "should carry Booleans as words through helpers and splits" (fun () ->
      let prelude =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
pick : Bool → N.Nat → N.Nat → N.Nat
pick true a b = a
pick false a b = b
not : Bool → Bool
not true = false
not false = true
even : N.Nat → Bool
even N.zero = true
even (N.suc N.zero) = false
even (N.suc (N.suc n)) = even n
flag : Bool
flag = true
|}
      in
      List.iter
        (fun (body, reference) ->
          (* Within the step budget even for the fold, whose step runs a
             nested loop of about k / 2 steps. *)
          both (prelude ^ body) (fun code ->
              for n = 0 to 100 do
                assert_eq ~expected:(Ok (reference n)) (Nat_jit.call code n)
              done))
        [
          ( main
              "N._+_ (pick (N._<_ x 10) (N._*_ x x) (N._+_ x 1)) (pick (not \
               (even x)) 1000 0)",
            fun n ->
              (if n < 10 then n * n else n + 1)
              + if n mod 2 = 1 then 1000 else 0 );
          ( main "pick (N._==_ x 7) 1 (pick flag 2 3)",
            fun n -> if n = 7 then 1 else 2 );
          (* A fold whose step selects with a Boolean helper. *)
          ( "sum : N.Nat → N.Nat\n\
             sum N.zero = 0\n\
             sum (N.suc k) = N._+_ (pick (even k) k 0) (sum k)\n" ^ main "sum x",
            fun n ->
              let total = ref 0 in
              for k = 0 to n - 1 do
                if k mod 2 = 0 then total := !total + k
              done;
              !total );
          (* A tail loop carrying a Boolean argument. *)
          ( "count : Bool → N.Nat → N.Nat → N.Nat\n\
             count b a N.zero = pick b a 0\n\
             count b a (N.suc n) = count (not b) (N.suc a) n\n"
            ^ main "count true 0 x",
            fun n -> if n mod 2 = 0 then n else 0 );
        ]);
  it "should return a Boolean word from a Nat → Bool entry" (fun () ->
      let body =
        {|open import Agda.Builtin.Bool using (Bool; true; false)
even : N.Nat → Bool
even N.zero = true
even (N.suc N.zero) = false
even (N.suc (N.suc n)) = even n
main : N.Nat → Bool
main n = even n
|}
      in
      let checked = check body in
      let entry = Check.Hir.global_count checked - 1 in
      assert_eq ~expected:(Ok Nat_jit.Boolean) (Nat_jit.kind checked ~entry);
      both body (fun code ->
          assert_eq
            ~expected:
              (Ok (Array.init 64 (fun n -> if n mod 2 = 0 then 1 else 0)))
            (Nat_jit.batch code (Array.init 64 Fun.id));
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 8193);
          assert_eq
            ~expected:
              (Error (Scalar.Limit "natural recursion budget exhausted"))
            (Nat_jit.call code 8194));
      let natural = check (main "x") in
      assert_eq ~expected:(Ok Nat_jit.Natural)
        (Nat_jit.kind natural ~entry:(Check.Hir.global_count natural - 1));
      let other =
        check "data T : Set where\n  t : T\nmain : N.Nat → T\nmain _ = t\n"
      in
      let entry = Check.Hir.global_count other - 1 in
      require (Result.is_error (Nat_jit.kind other ~entry)) "accepted Nat → T";
      require
        (Result.is_error (Nat_jit.prepare other ~entry))
        "prepared Nat → T");
  it "should admit transparent aliases in unary entry signatures" (fun () ->
      let aliases = {|Word : Set
Word = N.Nat

Result : Set
Result = Word
|} in
      let check_entry body expected_kind expected =
        let checked = check (aliases ^ body) in
        let entry = Check.Hir.global_count checked - 1 in
        assert_eq ~expected:(Ok expected_kind) (Nat_jit.kind checked ~entry);
        List.iter
          (fun native ->
            let code = Result.get_ok (Nat_jit.prepare ~native checked ~entry) in
            assert_eq ~expected:(Ok expected) (Nat_jit.batch code [| 0; 2; 7 |]))
          [ false; true ];
        require
          (Result.is_ok (Nat_jit.object_code ~max_bytes:max_int checked ~entry))
          "could not emit the aliased entry as an object"
      in
      check_entry {|main : Word → Result
main n = N.suc n
|} Nat_jit.Natural
        [| 1; 3; 8 |];
      check_entry
        {|open import Agda.Builtin.Bool using (Bool; false; true)

Flag : Set
Flag = Bool

main : Word → Flag
main N.zero = false
main (N.suc _) = true
|}
        Nat_jit.Boolean [| 0; 1; 1 |];
      check_entry
        {|Operation : Set
Operation = Word → Result

Entry : Set
Entry = Operation

main : Entry
main n = N.suc (N.suc n)
|}
        Nat_jit.Natural [| 2; 4; 9 |];
      check_entry
        {|open import Agda.Builtin.Bool using (Bool; false; true)

Flag : Set
Flag = Bool

Operation : Set
Operation = Word → Flag

main : Operation
main N.zero = false
main (N.suc _) = true
|}
        Nat_jit.Boolean [| 0; 1; 1 |];
      check_entry
        {|Ty : Set → Set
Ty A = A

main : Ty N.Nat → Ty Word
main n = N.suc n
|}
        Nat_jit.Natural [| 1; 3; 8 |];
      check_entry
        {|open import Agda.Builtin.Bool using (Bool; false; true)

Unary : Set → Set → Set
Unary A B = A → B

main : Unary Word Bool
main N.zero = false
main (N.suc _) = true
|}
        Nat_jit.Boolean [| 0; 1; 1 |]);
  it "should preserve opaque unary entry types" (fun () ->
      let checked =
        check
          {|abstract
  Hidden : Set
  Hidden = N.Nat

main : Hidden → Hidden
main n = n
|}
      in
      let entry = Check.Hir.global_count checked - 1 in
      assert_eq
        ~expected:
          (Error
             (Scalar.Unsupported_entry
                "entry must return the checked builtin natural type"))
        (Nat_jit.kind checked ~entry));
  it "should refuse opaque, implicit, and dependent unary signatures" (fun () ->
      List.iter
        (fun body ->
          let checked = check body in
          let entry = Check.Hir.global_count checked - 1 in
          assert_eq
            ~expected:
              (Error
                 (Scalar.Unsupported_entry
                    "expected an explicit Nat → Nat or Nat → Bool entry"))
            (Nat_jit.kind checked ~entry))
        [
          {|abstract
  Hidden : Set
  Hidden = N.Nat → N.Nat

  identity : Hidden
  identity n = n

main : Hidden
main = identity
|};
          {|Implicit : Set
Implicit = {n : N.Nat} → N.Nat

main : Implicit
main {n} = n
|};
          {|abstract
  Hidden : Set → Set
  Hidden A = A → A

  identity : Hidden N.Nat
  identity n = n

main : Hidden N.Nat
main = identity
|};
          {|Implicit : Set → Set
Implicit A = {x : A} → A

main : Implicit N.Nat
main {n} = n
|};
          {|open import Agda.Builtin.Bool using (Bool; true)

Result : N.Nat → Set
Result N.zero = N.Nat
Result (N.suc _) = Bool

main : (n : N.Nat) → Result n
main N.zero = 0
main (N.suc _) = true
|};
        ]);
  it "should bound signature reduction and restore the checker's fuel"
    (fun () ->
      let checked =
        check
          {|Iterate : N.Nat → Set → Set
Iterate N.zero A = A
Iterate (N.suc n) A = Iterate n A

Word : Set
Word = Iterate 750 N.Nat

Entry : Set
Entry = Word → Word

small : Entry
small n = N.suc n

main : Iterate 2048 (N.Nat → N.Nat)
main n = N.suc n
|}
      in
      let entry = Check.Hir.global_count checked - 1 in
      let fuel = Check.remaining_steps checked in
      assert_eq ~expected:(Error Scalar.visit_limit)
        (Nat_jit.kind checked ~entry);
      assert_eq ~expected:fuel (Check.remaining_steps checked);
      assert_eq ~expected:(Ok Nat_jit.Natural)
        (Nat_jit.kind checked ~entry:(entry - 1));
      assert_eq ~expected:fuel (Check.remaining_steps checked));
  it "should reject unrepresented functions before publishing code" (fun () ->
      List.iter
        (fun body ->
          match prepare true body with
          | Error (Scalar.Unsupported_entry _) -> ()
          | _ -> Test.fail ("unexpected runtime entry in " ^ body))
        [
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N._+_ (move (N.suc a) k) (move a k)
|}
          ^ main "move 0 x";
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N._+_ (move (N.suc (N.suc a)) k) (move (N._+_ a 3) k)
|}
          ^ main "move 0 x";
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N.suc (move (N._+_ a k) k)
|}
          ^ main "move 0 x";
          {|move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N.suc (move (N._*_ a 3) k)
|}
          ^ main "move 0 x";
          {|add : N.Nat → N.Nat → N.Nat
add a b = N._-_ a b
move : N.Nat → N.Nat → N.Nat
move a N.zero = a
move a (N.suc k) = N.suc (move (add a 2) k)
|}
          ^ main "move 0 x";
          {|copy : N.Nat → N.Nat → N.Nat → N.Nat
copy a b N.zero = a
copy a b (N.suc k) = N.suc (copy (N.suc b) b k)
|}
          ^ main "copy x x x";
          "swap : N.Nat → N.Nat → N.Nat → N.Nat\n\
           swap a N.zero b = a\n\
           swap a (N.suc k) b = N.suc (swap b k a)\n" ^ main "swap 1 x 2";
          {|shift : N.Nat → N.Nat → N.Nat
shift a N.zero = a
shift a (N.suc N.zero) = a
shift a (N.suc (N.suc k)) = N._+_ (shift (N.suc a) k) (shift a (N.suc k))
|}
          ^ main "shift 0 x";
          "postulate main : N.Nat → N.Nat\n";
          "postulate op : N.Nat → N.Nat → N.Nat\n\
           main : N.Nat → N.Nat\n\
           main = op 5\n";
          "{-# NON_TERMINATING #-}\nmain : N.Nat → N.Nat\nmain = main\n";
          "main : N.Nat\nmain = 0\n";
          "main : {x : N.Nat} → N.Nat\nmain {x} = x\n";
          "{-# NON_TERMINATING #-}\n\
           main : N.Nat → N.Nat\n\
           main N.zero = 0\n\
           main (N.suc x) = N.suc (main (N.suc x))\n";
          "{-# NON_TERMINATING #-}\n\
           main : N.Nat → N.Nat\n\
           main N.zero = main 0\n\
           main (N.suc x) = N.suc (main x)\n";
          "{-# NON_TERMINATING #-}\nmain : N.Nat → N.Nat\nmain n = main n\n";
          "postulate unknown : N.Nat\n\
           main : N.Nat → N.Nat\n\
           main N.zero = 0\n\
           main (N.suc _) = unknown\n";
          "postulate unknown : N.Nat\n" ^ main "N._+_ x unknown";
        ]);
  it "should bound expansion even when a helper discards its input" (fun () ->
      let aliases n =
        "a0 : N.Nat\na0 = 0\n"
        ^ String.concat ""
            (List.init n (fun i ->
                 Printf.sprintf "a%d : N.Nat\na%d = a%d\n" (i + 1) (i + 1) i))
        ^ main ("a" ^ string_of_int n)
      in
      both (aliases 254) (fun code ->
          assert_eq ~expected:(Ok 0) (Nat_jit.call code 77));
      assert_eq ~expected:(Error Scalar.visit_limit)
        (prepare true (aliases 255)))
