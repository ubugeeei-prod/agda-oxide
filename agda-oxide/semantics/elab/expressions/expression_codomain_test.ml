let register it =
  it "should retain the family of an inferred local equality" (fun () ->
      let check eval_mode depth use =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k (suc n))
data Wrap (P : Nat → Set) : Set where
  box : Wrap P
F : Nat → Set
F n = Wrap (λ k → grow %d n ≡ grow %d k)

data Same {ℓ} {A : Set ℓ} : A → A → Set ℓ where
  eq : {x : A} → Same x x
lemma : (k : Nat) → Same {A = F k} box box
lemma k = eq
%s
  where
    α = λ (k : Nat) → lemma k
|}
            depth depth use
        in
        Check.run ~path:"Demo.agda" ~max_steps:10_000 ~eval_mode
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          let local = {|choose : Nat → Nat
choose n = n|} in
          Test.require
            (Result.is_ok (check mode 13 local))
            "expanded the inferred family";
          let apply argument =
            check mode 2
              ({|choose : (n : Nat) → Same {A = F n} box box
choose n = α |}
             ^ argument)
          in
          Test.require (Result.is_ok (apply "n")) "lost the argument";
          let err = Result.get_error (apply "(suc n)") in
          Test.assert_eq ~expected:Check.Typing err.kind;
          Test.require (Test.contains err.message "!=<") err.message)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should infer blocked order indices selected by the same field" (fun () ->
      let check eval_mode options target =
        let source =
          Printf.sprintf
            {|
{-# OPTIONS --safe --without-K %s #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
data Empty : Set where
le : Nat → Nat → Set
le zero n = ⊤
le (suc m) zero = Empty
le (suc m) (suc n) = le m n
lt : Nat → Nat → Set
lt m n = le (suc m) n
record Order : Set₁ where
  field _<_ : Nat → Nat → Set
open Order {{...}} using (_<_)
instance
  natural : Order
  natural ._<_ = lt
step : (m n : Nat) → m < n → m < n
step m n p = p
test : (m n : Nat) → m < n → %s
test m n p = step _ _ p
|}
            options target
        in
        Check.run ~eval_mode ~path:"Demo.agda" (Source.of_string source)
      in
      List.iter
        (fun mode ->
          let lossy = "--lossy-unification" in
          Test.require
            (Result.is_ok (check mode lossy "m < n"))
            "lost the selected order";
          let reject options target message =
            let error = Result.get_error (check mode options target) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message message) error.message
          in
          reject lossy "n < m" "!=<";
          reject "" "m < n" "unsolved")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  let check_family eval_mode option test =
    let source =
      Printf.sprintf
        {|{-# OPTIONS --safe --without-K %s #-}
module Demo where
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Sigma using (Σ; _,_; fst)
open import Agda.Builtin.List using (List)
O : (a : Level) → Set (lsuc a)
O a = Σ (Set a) (λ X → X → X → Set a)

mul : ∀ {a b} → O a → O b → O (a ⊔ b)
mul x y = Σ (fst x) (λ _ → fst y) , (λ _ _ → Σ (fst x) (λ _ → fst y))
module _ {a b : Level} (x : O a) (y : O b) where
  Good : List (fst (mul x y)) → Set b
  Good xs = fst y
  Seq : Set (a ⊔ b)
  Seq = Σ (List (fst (mul x y))) Good
  first : Seq → List (fst (mul x y))
  first = fst
pow : ∀ {a b} → O a → O b → O (a ⊔ b)
pow x y = Seq x y , (λ _ _ → Seq x y)
%s
|}
        option test
    in
    Check.run ~eval_mode ~path:"Demo.agda" (Source.of_string source)
  in
  it "should recover both record arguments of a projected list family"
    (fun () ->
      let check eval_mode option rhs =
        check_family eval_mode option
          (Printf.sprintf
             {|
test : ∀ {a} (x y : O a) (n : fst (pow x y)) →
       first _ _ n ≡ first %s n
test x y n = refl
|}
             rhs)
      in
      List.iter
        (fun mode ->
          let lossy = "--lossy-unification" in
          Test.require
            (Result.is_ok (check mode lossy "_ _"))
            "lost the relation fields";
          let reject option args message =
            let error = Result.get_error (check mode option args) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message message) error.message
          in
          reject "" "_ _" "unsolved";
          reject lossy "y x" "!=<")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should preserve a map's family in a dependent pair pattern" (fun () ->
      let check mode option index =
        check_family mode option
          (Printf.sprintf
             {|
Sim : ∀ {a} → O a → O a → Set a
Sim x y = Σ (fst x → fst y) (λ _ → fst x)
test : ∀ {a} (x y z : O a) → Set a
test x y z = ((f , _) : Sim (pow x y) (pow x z)) →
             (n : fst (pow x %s)) →
             first _ _ (f n) ≡ first _ _ (f n)
|}
             index)
      in
      List.iter
        (fun mode ->
          let lossy = "--lossy-unification" in
          Test.require
            (Result.is_ok (check mode lossy "y"))
            "expanded the map's result";
          let reject option index message =
            let error = Result.get_error (check mode option index) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message message) error.message
          in
          reject "" "y" "unsolved";
          reject lossy "z" "!=<")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should keep mapped record endpoints while a nested signature is open"
    (fun () ->
      let check eval_mode max_steps depth witness =
        let source =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_)
data Same {a : Level} {A : Set a} : A → A → Set a where
  refl : {x : A} → Same x x
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n y))
build : Nat → Σ Nat (λ _ → Tree)
build n = n , grow %d n
make : (n : Nat) → Same (build n) (build n)
make n = refl
inv : {A : Set} {x y : A} → Same x y → Same y x
inv refl = refl
test : (n : Nat) → Same (build n) (build n)
test n = aux n
  where
    aux : (k : _) → Same (build n) (build n)
    aux k = step
      where
        step = %s
|}
            depth witness
        in
        Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          let verify steps good bad =
            Test.require
              (Result.is_ok (check mode steps 8 good))
              "expanded both fields of the local proof";
            let error = Result.get_error (check mode steps 2 bad) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message "!=<") error.message
          in
          verify 10_000 "make n" "make k";
          verify 24_000 "inv (make n)" "inv (make k)")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should retain the indices of an inferred function and its pointwise proof"
    (fun () ->
      let check eval_mode depth witness =
        let source =
          Source.of_string
            (Printf.sprintf
               {|{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Same {a : Level} {A : Set a} : A → A → Set a where
  refl : {x : A} → Same x x
data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
  later : (Nat → Tree) → Tree
grow : Nat → Nat → Tree
grow zero x = leaf x
grow (suc n) x = later (λ y → fork (grow n x) (grow n y))
build : Nat → Nat → Tree
build n = λ z → fork (leaf n) (grow %d z)
Property : (Nat → Tree) → Set
Property f = (x : Nat) → Same (f x) (f x)
make : (n : Nat) → Property (λ x → build n x)
make n x = refl
test : (n : Nat) → Property (λ x → build n x)
test n = aux n
  where
    aux : (k : Nat) → Property (λ x → build n x)
    aux k = step
      where
        step = %s
|}
               depth witness)
        in
        Check.run ~eval_mode ~max_steps:10_000 ~path:"Demo.agda" source
      in
      List.iter
        (fun eval_mode ->
          List.iter
            (fun apply ->
              Test.require
                (Result.is_ok (check eval_mode 8 (apply "n")))
                "expanded a nested function type";
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check eval_mode 2 (apply "k"))).kind)
            [ (fun n -> "make " ^ n); (fun n -> "λ x → make " ^ n ^ " x") ])
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should leave the label of an unselected predicate unresolved" (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      Source_cases.rejects ~options
        {|open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Bundle : Set₁ where
  field
    Carrier : Set
    label : Nat
record PropBox : Set₁ where
  constructor box
  field
    Carrier : Set
    tag : Nat
holds : Nat → PropBox → Set
holds _ (box A _) = A
Property : (b : Bundle) → Bundle.Carrier b → PropBox
Property b n = box ((x : Bundle.Carrier b) → x ≡ n) (Bundle.label b)
postulate
  given : (b : Bundle) (n : Bundle.Carrier b) → holds (Bundle.label b) (Property b n)
recover : (b : Bundle) → (n : Bundle.Carrier b) → holds (Bundle.label b) (Property b n) → Bundle
recover b _ _ = b
example : (b : Bundle) → Bundle.Carrier b → Bundle
example b n = recover _ n witness
  where
  module _ where
    witness = given b n
check : (b : Bundle) (n : Bundle.Carrier b) → example b n ≡ b
check b n = refl
|}
        "unsolved metavariable");
  it "should use named predicates in an inferred local function type" (fun () ->
      let options = "{-# OPTIONS --without-K --lossy-unification #-}\n" in
      let source predicate =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Bundle : Set₁ where
  field
    Carrier : Set
    label : Nat
Property : (b : Bundle) → Bundle.Carrier b → Set
Property b n = (x : Bundle.Carrier b) → x ≡ n
Mapping : (b : Bundle) → (Bundle.Carrier b → Bundle.Carrier b) → Set
Mapping b f = (x : Bundle.Carrier b) → f x ≡ x
Constant : (b : Bundle) → (Bundle.Carrier b → Bundle.Carrier b) → Set
Constant b _ = (x : Bundle.Carrier b) → x ≡ x
postulate
  given : (b : Bundle) (n : Bundle.Carrier b) → %s
recover : (b : Bundle) → (n : Bundle.Carrier b) → (%s) → Bundle
recover b _ _ = b
example : (b : Bundle) → Bundle.Carrier b → Bundle
example b n = recover _ n witness
  where
  module _ where
    witness = given b n
check : (b : Bundle) (n : Bundle.Carrier b) → example b n ≡ b
check b n = refl
|}
          predicate predicate
      in
      Source_cases.accepts ~options (source "Property b n → Property b n");
      let reject predicate =
        Source_cases.rejects ~options (source predicate) "unsolved metavariable"
      in
      reject "Bundle.Carrier b → n ≡ n";
      reject "(x : Bundle.Carrier b) → x ≡ n";
      reject "Mapping b (λ x → x)";
      reject "Constant b (λ x → x)");
  it
    "should skip the index of a constant record family until conversion needs \
     the field" (fun () ->
      let check ?(dependent = false) mode n output =
        let family, proof, goal =
          if dependent then ("λ x → x ≡ 7", "refl", "7 ≡ 7")
          else ("λ _ → Nat", "1", "Nat")
        in
        let code =
          Printf.sprintf
            {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair (F : Nat → Set) : Set where
  constructor pair
  field
    fst : Nat
    snd : F fst
open Pair
Goal : Set
Goal = Pair (%s)
spin : Nat → Goal
spin zero = pair 7 %s
spin (suc n) = spin n
proof : Goal
proof = spin %d
result : %s
result = snd proof
%s
|}
            family proof n goal output
        in
        Check.run ~eval_mode:mode ~max_steps:100_000 ~path:"Demo.agda"
          (Source.of_string code)
      in
      List.iter
        (fun mode ->
          let force k =
            Printf.sprintf "forced : result ≡ %d\nforced = refl" k
          in
          let succeeds n output =
            Test.require
              (Result.is_ok (check mode n output))
              "failed to retain the checked projection"
          in
          let fails expected n output =
            Test.assert_eq ~expected
              (Result.get_error (check mode n output)).kind
          in
          Test.require
            (Result.is_ok (check ~dependent:true mode 4 ""))
            "did not use the index of a dependent family";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check ~dependent:true mode 30000 "")).kind;
          succeeds 30000 "";
          succeeds 4 (force 1);
          fails Check.Typing 4 (force 0);
          fails Check.Resource 30000 (force 1))
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should infer a dependent projection without computing its proof"
    (fun () ->
      let source =
        {|
{-# OPTIONS --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
data Ex {A : Set} (F : A → Set) : Set where
  pack : (x : A) → F x → Ex F
first : ∀ {A : Set} {F : A → Set} → Ex F → A
first (pack x p) = x
second : ∀ {A : Set} {F : A → Set} → (p : Ex F) → F (first p)
second (pack x p) = p
Goal : Set
Goal = Ex (λ x → Ex (λ y → x ≡ suc y))
spin : Nat → Goal
spin zero = pack 1 (pack 0 refl)
spin (suc n) = spin n
theorem : Nat → Goal
theorem n = spin n

pair : Nat → Nat → Goal
pair ignored n = spin n

result : Nat
result = |}
      in
      let check mode steps body =
        Check.run ~eval_mode:mode ~max_steps:steps ~path:"Demo.agda"
          (Source.of_string (source ^ body ^ "\n"))
      in
      let large = "first (second (theorem 30000))" in
      let force n k =
        Printf.sprintf
          "first (second (theorem %d))\nforced : result ≡ %d\nforced = refl" n k
      in
      List.iter
        (fun mode ->
          let succeeds input =
            Test.require
              (Result.is_ok (check mode 100_000 input))
              "failed to retain the checked proof"
          in
          let fails expected steps input =
            Test.assert_eq ~expected
              (Result.get_error (check mode steps input)).kind
          in
          succeeds large;
          succeeds "first (second (pair 0 30000))";
          succeeds (force 4 0);
          fails Check.Typing 100_000 (force 4 1);
          fails Check.Typing 100_000 "first (second (theorem Set))";
          fails Check.Typing 100_000 "first (second (theorem _))";
          fails Check.Resource 100_000 (force 30000 0);
          fails Check.Resource 100 large)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ];
      let path = "Demo.agda" in
      let load _ = Check.Missing in
      let editor cache interrupt body =
        let text = Source.of_string (source ^ body ^ "\n") in
        let syntax =
          Result.get_ok (Result.bind (Check.scan ~path text) Check.parse)
        in
        Check.from_syntax_editor ~interrupt cache ~max_steps:100_000 ~path ~load
          ~speculate:(fun () -> (load, fun () -> load))
          syntax
      in
      let boundaries = ref 0 in
      let count () =
        incr boundaries;
        false
      in
      ignore (Result.get_ok (editor (Check.editor_imports ()) count large));
      let cache = Check.editor_imports () in
      let after_result () =
        decr boundaries;
        !boundaries < 0
      in
      let forced = force 30000 0 in
      Test.raises ~expected:"Check.Cancelled"
        ~matches:(function Check.Cancelled -> true | _ -> false)
        (fun () -> ignore (editor cache after_result forced));
      let resumed = editor cache (fun () -> false) forced in
      Test.assert_eq ~expected:Check.Resource (Result.get_error resumed).kind)
