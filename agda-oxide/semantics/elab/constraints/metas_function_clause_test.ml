let register it =
  it "should recheck a function clause when its second index becomes known"
    (fun () ->
      let source quantity argument =
        Printf.sprintf
          {|{-# OPTIONS --erasure #-}
module Test where
data Kind : Set where
  fn other : Kind
record Box (%sA : Set) : Set where
  constructor box
  field @0 val : A
F : Set → Kind → Set → Set
F A fn B = A → B
F A other B = Box A
record One : Set where
postulate use : {@0 A B : Set} {k j : Kind} → One → F (Box (F A k B)) j (F (Box A) k (Box B))
test : {k : Kind} {@0 A B : Set} → @0 F A k B → F (Box A) k (Box B)
test x = use _ %s
|}
          quantity argument
      in
      Source_cases.accepts ~bare:true (source "@0 " "(box x)");
      Source_cases.rejects ~bare:true (source "" "(box x)")
        "unsolved metavariable";
      Source_cases.rejects ~bare:true (source "@0 " "_") "unsolved metavariable");
  it "should check erased captures when replaying a function clause" (fun () ->
      let source quantity choice =
        Printf.sprintf
          {|{-# OPTIONS --erasure --hidden-argument-puns #-}
module Test where
data Kind : Set where
  fn other : Kind
data Tag : Set where
  tag : Tag
record Box (%sA : Set) : Set where
  constructor box
  field %sval : A
F : %sSet → Kind → Set
F A fn = Box A → Box A
F A other = Box A
postulate use : {@0 A : Set} {k : Kind} → Tag → F A k
test : {@0 A : Set} → Box A → Box A
test {A} x = use {A} %stag x
|}
          quantity quantity quantity choice
      in
      Source_cases.accepts ~bare:true (source "@0 " "");
      Source_cases.rejects ~bare:true (source "" "") "is not a function type";
      Source_cases.rejects ~bare:true
        (source "@0 " "{k = other} ")
        "is not a function type");
  it "should settle a local projected pair before specializing the endpoints"
    (fun () ->
      let source pair =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma
ap : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
ap f refl = refl
data N : Set where
  z : N
  suc : N → N
data Tag (a : N) : Set where
  tag : Tag a
record R : Set₁ where
  field T : {b : N} → Σ N (λ _ → N) → Set
module M (r : R) (a : N) (t : Tag a)
         (op : {p : Σ N (λ _ → N)} → Tag (fst p) → (N → N) → R.T r {a} p) where
  link : {A : Set} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
  link _ refl refl = refl
  trial : (s b : N) → (λ (x : N) → x) ≡ (λ x → suc x) →
          op {a , s} t (λ x → x) ≡ op {a , s} t (λ x → suc x)
  trial s b p = last
   where
    last = link (op%s t (λ x → x)) result refl
     where
      result = ap (λ - → op t -) p
|}
          pair
      in
      let check eval_mode =
        let run max_steps arg =
          Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
            (Source.of_string (source arg))
        in
        (match run 50_000 "" with
        | Ok result -> Test.assert_eq ~expected:13 (Check.declarations result)
        | Error d -> Test.failf "%s" d.message);
        let d = Result.get_error (run 50_000 " {a , b}") in
        Test.assert_eq ~expected:Check.Typing d.kind;
        Test.require (Test.contains d.message "!=<") d.message;
        Test.assert_eq ~expected:Check.Resource
          (Result.get_error (run 100 "")).kind
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should leave an implicit argument absent from the result open" (fun () ->
      Source_cases.rejects ~bare:true
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality
ap : ∀ {A B : Set} {x y : A} (f : A → B) → x ≡ y → f x ≡ f y
ap f refl = refl
data N : Set where
  z : N
  suc : N → N
module M (op : {s : N} → (N → N) → N) where
  trial : (s : N) → (λ x → suc (suc x)) ≡ (λ x → suc x) →
          op {s} (λ x → suc (suc x)) ≡ op {s} (λ x → suc x)
  trial s p = ap (λ - → op -) p
|}
        "unsolved metavariable");
  it "should infer the predecessor from the actual argument of a stuck family"
    (fun () ->
      let source index result =
        Printf.sprintf
          {|{-# OPTIONS --safe #-}
module Demo where
data N : Set where
  z : N
  s : N → N
P : Set → N → Set
P A z = N
P A (s n) = A → P A n
record R : Set₁ where
  field T : Set → N → Set
        op : {A : Set} {n : N} → P (T A n) n
module M (r : R) where
  open R r
  g : {A : Set} → T A %s → %s
  g x = op x
|}
          index result
      in
      let run eval_mode max_steps index result =
        Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
          (Source.of_string (source index result))
      in
      let check eval_mode =
        let accept index result =
          match run eval_mode 10_000 index result with
          | Ok checked ->
              Test.assert_eq ~expected:11 (Check.declarations checked)
          | Error d -> Test.failf "%s" d.message
        in
        accept "(s z)" "N";
        accept "(s (s z))" "T A (s (s z)) → N";
        let reject index =
          let d = Result.get_error (run eval_mode 10_000 index "N") in
          Test.assert_eq ~expected:Check.Typing d.kind;
          Test.require (Test.contains d.message "!=<") d.message
        in
        reject "z";
        reject "(s (s z))";
        Test.assert_eq ~expected:Check.Resource
          (Result.get_error (run eval_mode 100 "(s z)" "N")).kind
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should leave an unconstrained predecessor unsolved" (fun () ->
      Source_cases.rejects ~bare:true
        {|{-# OPTIONS --safe #-}
module Demo where
data N : Set where
  z : N
  s : N → N
P : Set → N → Set
P A z = N
P A (s n) = A → N
record R : Set₁ where
  field T : Set → N → Set
        op : {n : N} → P N n
module M (r : R) where
  open R r
  g : N → N
  g x = op x
|}
        "unsolved metavariable");
  it "should not choose among two clauses exposing a function" (fun () ->
      Source_cases.rejects ~bare:true
        {|{-# OPTIONS --safe #-}
module Demo where
data N : Set where
  z : N
  s t : N → N
P : Set → N → Set
P A z = N
P A (s n) = A → P A n
P A (t n) = A → P A n
record R : Set₁ where
  field T : Set → N → Set
        op : {A : Set} {n : N} → P (T A n) n
module M (r : R) where
  open R r
  g : {A : Set} → T A (s z) → N
  g x = op x
|}
        "is not a function type")
