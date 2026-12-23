let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should specialize named functions without expanding their result"
    (fun () ->
      let check eval_mode max_steps height rhs name =
        let source =
          Source.of_string
            (Printf.sprintf
               {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  tip : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero x = tip x
grow (suc n) x = fork (grow n x) (grow n (suc x))
big : Nat → Tree
big = grow %d
data Witness (t : Tree) : Set where
  proof : Witness t
module Take (f : Nat → Tree) where
  check : (n : Nat) → Witness (f n) → Nat
  check _ _ = zero
  count : Nat
  count = zero
answer : Nat → Nat
answer n = %s
  where open Take %s
|}
               height rhs name)
        in
        Check.run ~eval_mode ~max_steps ~path:"Demo.agda" source
      in
      List.iter
        (fun mode ->
          Test.assert_eq ~expected:12
            (Check.declarations
               (Result.get_ok (check mode 6500 12 "count" "big")));
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check mode 100 12 "count" "big")).kind;
          let reject rhs name message =
            let d = Result.get_error (check mode 6500 3 rhs name) in
            Test.assert_eq ~expected:Check.Typing d.kind;
            Test.require (Test.contains d.message message) d.message
          in
          reject "check n 0" "big" "!=<";
          reject "count" "_" "unsolved metavariable")
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should substitute module arguments under reclosed lambdas" (fun () ->
      let core = Term.create () in
      let binder = Term.explicit "x" in
      let parameter = Term.Sort Term.Level_universe in
      let inherited =
        {
          binder with
          Term.transport_levels = Term.Open_levels (Term.Var 1, Term.Var 2);
        }
      in
      let body = Term.Lam (inherited, Term.App (Term.Var 1, Term.Var 0)) in
      let member = Term.Pi (binder, parameter, body) in
      Test.assert_eq
        ~expected:(Some (Term.Lam (binder, Term.App (parameter, Term.Var 0))))
        (Applied_modules.MemberSignatures.specialized core ~shift:false
           [| parameter |] 1 member);
      Test.assert_eq
        ~expected:(Some (Term.Lam (binder, Term.App (Term.Var 1, Term.Var 0))))
        (Applied_modules.MemberSignatures.specialized core ~shift:true
           [| Term.Var 0 |] 1 member));
  it
    "should rename hidden projection parameters without expanding record \
     indices" (fun () ->
      let source depth =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Tree
  pair : Tree → Tree → Tree
build : Nat → Tree → Tree
build zero x = x
build (suc n) x = pair (build n x) (build n x)
record Box : Set where
  constructor box
  field tree : Tree → Tree
make : Level → Box
make _ = box (λ x → build %d x)
record Family (l : Level) (b : Box) : Set where
  field value : Tree
record Packed (ℓ : Level) : Set where
  field payload : Family ℓ (make ℓ)
module Use (k : Level) {ℓ} (p : Packed ℓ) where
  open Packed p public using (payload)
|}
          depth
      in
      let local receiver result =
        Printf.sprintf
          {|
view : ∀ {ℓ} → Packed ℓ → Tree
view p = %s
  where
  open Packed %s using (payload)
|}
          result receiver
      in
      let wrapper =
        {|
record Wrapper (ℓ : Level) : Set where
  field p : Packed ℓ
  open Packed p public using (payload)
|}
      in
      let builder =
        {|
factory : (ℓ : Level) → Packed ℓ
factory _ = record { payload = record { value = leaf } }
module Applied (ℓ : Level) where
  open Packed (factory ℓ) public using (payload)
|}
      in
      let input =
        Source.of_string (source 12 ^ local "p" "leaf" ^ wrapper ^ builder)
      in
      let check max_steps = Check.run ~max_steps input in
      let steps = Source_cases.least_steps ~limit:3000 check in
      ignore (Result.get_ok (check steps));
      Test.assert_eq ~expected:Check.Resource
        (Result.get_error (check (steps - 1))).kind;
      let read index =
        source 0 ^ "  read : Family " ^ index ^ " (make ℓ)\n  read = payload\n"
      in
      accepts ~bare:true (read "ℓ");
      rejects ~bare:true (read "k") "!=<";
      rejects ~bare:true (source 0 ^ local "p" "payload") "!=< Tree";
      rejects ~bare:true (source 0 ^ local "_" "leaf") "unsolved metavariable";
      let project index =
        source 0 ^ wrapper
        ^ Printf.sprintf
            {|read : ∀ {i j : Level} → Wrapper i → Family %s (make i)
read p = Wrapper.payload p
|}
            index
      in
      accepts ~bare:true (project "i");
      rejects ~bare:true (project "j") "Wrapper i !=< Wrapper j";
      let applied index =
        source 0 ^ builder
        ^ Printf.sprintf
            {|read : ∀ (i j : Level) → Family %s (make i)
read i j = Applied.payload i
|}
            index
      in
      accepts ~bare:true (applied "i");
      rejects ~bare:true (applied "j") "!=< Family j")
