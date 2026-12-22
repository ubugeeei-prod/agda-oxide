let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should infer a section level from its application to a record" (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let prefix =
        {|
open import Agda.Primitive using (Level; _⊔_)
data U : Set where
  tt : U
record Lift (i : Level) : Set i where
  constructor up
  field down : U
record _⇒_ {i j} (A : Set i) (B : Set j) : Set (i ⊔ j) where
  constructor map
  field run : A → B
open _⇒_ using (run)
_∘_ : ∀ {i j k} {A : Set i} {B : Set j} {C : Set k} → B ⇒ C → A ⇒ B → A ⇒ C
f ∘ g = map (λ x → run f (run g x))
lower : ∀ {i} → Lift i ⇒ U
lower = map Lift.down
_$_ : ∀ {i j} {A : Set i} {B : A → Set j} → ((x : A) → B x) → (x : A) → B x
f $ x = f x
|}
      in
      let test result =
        prefix ^ "test : ∀ {a} {A : Set a} → A → Lift a ⇒ " ^ result
        ^ {|
test x = (_∘ lower) $ map (λ _ → x)
|}
      in
      accepts ~bare:true ~options (test "A");
      let local result =
        prefix ^ {|
module _ {a} (A : Set a) where
  test : A → Lift a ⇒ |}
        ^ result ^ {|
  test x = (_∘ lower) $ map (λ _ → x)
|}
      in
      accepts ~bare:true ~options (local "A");
      rejects ~bare:true ~options (local "U") "!=<";
      rejects ~bare:true ~options (test "U") "!=<";
      rejects ~bare:true ~options
        (prefix
       ^ {|
ask : ∀ {i j} {A : Set i} {B : A → Set j} → ((x : A) → B x) → Level
ask {j = j} _ = j
test : ∀ {a} {A : Set a} → A → Level
test {a} {A} x = ask {A = U ⇒ A} (_∘ lower)
|}
        )
        "unsolved metavariable");
  it "should infer a section level from both endpoints below a joined universe"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

record O (a : Level) : Set (lsuc a) where
  constructor box
  field T : Set a

data U (a : Level) : Set a where

unit : {a : Level} → O a
unit {a} = box (U a)

_⊑_ : {a b : Level} → O a → O b → Set (a ⊔ b)
A ⊑ B = O.T A → O.T B

transport : {a b : Level} {X : Set a} (A : X → Set b) {x y : X}
          → x ≡ y → A x → A y
transport A refl z = z

module _ {a b : Level} (e : (x y : O (a ⊔ b)) → x ≡ y) where
  β : O (a ⊔ b)
  β = unit

  f : β ⊑ unit {%s} → β ⊑ unit {%s}
  f k = transport (_⊑ unit) (e unit β) k
|}
          left right
      in
      List.iter
        (fun options ->
          accepts ~options (source "a" "a");
          accepts ~options (source "b" "b");
          rejects ~options (source "a" "b") "unsolved metavariable")
        [
          "{-# OPTIONS --safe --without-K #-}\n";
          "{-# OPTIONS --safe --without-K --lossy-unification #-}\n";
        ]);
  it "should infer the universe of a section from both record endpoints"
    (fun () ->
      let check eval_mode max_steps body =
        let source =
          {|
{-# OPTIONS --safe --without-K --lossy-unification #-}
module Demo where

open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

record O (a : Level) : Set (lsuc a) where
  constructor box
  field T : Set a

data U (a : Level) : Set a where

unit : {a : Level} → O a
unit {a} = box (U a)

_⊑_ : {a b : Level} → O a → O b → Set (a ⊔ b)
A ⊑ B = O.T A → O.T B

transport : {a b : Level} {X : Set a} (A : X → Set b) {x y : X}
          → x ≡ y → A x → A y
transport A refl z = z

apply : {a : Level} (x : O a) → x ⊑ x → x ⊑ x
apply x k = k

module _ {a : Level} (e : (x y : O a) → x ≡ y) where
  β : O a
  β = unit

|}
          ^ body
        in
        Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
          (Source.of_string source)
      in
      let transfer result =
        "  f : β ⊑ β → " ^ result
        ^ {|
  f k = transport (unit ⊑_) (e unit β) k
|}
      in
      let inferred =
        {|  f : β ⊑ β → β ⊑ β
  f k = apply unit (transport (unit ⊑_) (e unit β) k)
|}
      in
      let ambiguous =
        {|  level : {b : Level} → (O a → Set b) → Level
  level {b} _ = b

  f : Level
  f = level (unit ⊑_)
|}
      in
      List.iter
        (fun mode ->
          let correct = transfer "β ⊑ β" in
          Test.require
            (Result.is_ok (check mode 10_000 correct))
            "did not recover the section's universe";
          Test.require
            (Result.is_ok (check mode 10_000 inferred))
            "missed a level fixed by the enclosing application";
          let failure steps body =
            (Result.get_error (check mode steps body)).kind
          in
          Test.assert_eq ~expected:Check.Typing
            (failure 10_000 (transfer "unit {lsuc a} ⊑ β"));
          Test.assert_eq ~expected:Check.Typing (failure 10_000 ambiguous);
          Test.assert_eq ~expected:Check.Resource (failure 100 correct))
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it
    "should infer the level of transport across a dependent pair in ordinary \
     mode" (fun () ->
      let check eval_mode max_steps ~paired lhs =
        let source =
          {|
{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
back : ∀ {a b} {X : Set a} (P : X → Set b) {x y : X} → x ≡ y → P y → P x
back P refl p = p
data Unit {a : Level} : Set a where
 tt : Unit
Ord : (a : Level) → Set (lsuc a)
Ord a = Σ (Set a) (λ X → X → X)
box : ∀ {a} → Set a → Ord a
box X = X , (λ x → x)
el : ∀ {a} → Ord a → Set a
el = Σ.fst
one : ∀ {a} → Ord a
one = box Unit
infixl 6 _+_
_+_ : ∀ {a} → Ord a → Ord a → Ord a
x + y = box (el x → el y)
two : ∀ {a} → Ord a
two = one + one
infix 4 _≤_
_≤_ : ∀ {a b} → Ord a → Ord b → Set (a ⊔ b)
|}
          ^ (if paired then
               {|
x ≤ y = Σ (el x → el y) (λ _ → el x → el y)
same : ∀ {a} (x : Ord a) → x ≤ x
same x = (λ i → i) , (λ i → i)
|}
             else
               {|
x ≤ y = el x → el y
same : ∀ {a} (x : Ord a) → x ≤ x
same x t = t
|})
          ^ {|
module _ {a : Level} (X : Set a) where
 P : Ord a
 P = box X
 outer : P ≡ one → one {a} + one ≤ P + one
 outer p = back (λ z → |}
          ^ lhs ^ {| + one ≤ z + one) p (same two)
|}
        in
        Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
          (Source.of_string source)
      in
      List.iter
        (fun mode ->
          Test.require
            (Result.is_ok (check mode 100_000 ~paired:true "one"))
            "missed the endpoint equated through a shared join";
          Test.require
            (Result.is_ok (check mode 100_000 ~paired:false "one"))
            "missed the two direct endpoints";
          Test.assert_eq ~expected:Check.Typing
            (Result.get_error (check mode 100_000 ~paired:true "one {lsuc a}"))
              .kind;
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check mode 100 ~paired:true "one")).kind)
        [ Term.Reference; Term.Cached; Term.Projection; Term.Native ]);
  it "should infer a section level at a repeated variable endpoint" (fun () ->
      let source options result proof =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module Demo where
open import Agda.Primitive using (Level; lsuc; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)

record O (a : Level) : Set (lsuc a) where
  constructor box
  field T : Set a

data U (a : Level) : Set a where

unit : {a : Level} → O a
unit {a} = box (U a)

_⊑_ : {a b : Level} → O a → O b → Set (a ⊔ b)
A ⊑ B = O.T A → O.T B

transport : {a b : Level} {X : Set a} (A : X → Set b) {x y : X}
          → x ≡ y → A x → A y
transport A refl z = z

id : {l : Level} (x : O l) → x ⊑ x
id x t = t

test : {a : Level} (x : O a) → unit {a} ≡ x → %s
test {a} x e = transport (unit ⊑_) e %s
|}
          options result proof
      in
      let run options =
        let input = source options in
        let proof = "(id (unit {a}))" in
        accepts ~bare:true (input "unit ⊑ x" proof);
        rejects ~bare:true (input "unit {lsuc a} ⊑ x" proof) "!=<";
        rejects ~bare:true (input "unit ⊑ x" "_") "unsolved"
      in
      List.iter run [ ""; "--lossy-unification" ]);
  it "should infer a nested section only with evidence for both levels"
    (fun () ->
      let core = Term.create () in
      core.call_inference <- Term.Unique;
      let outer = Term.fresh_meta core in
      let inner = Term.fresh_meta core in
      let app operand_raw = Term.EApp { Term.operand_raw } in
      let var i = Term.VRigid (i, []) in
      let parent x = Term.VFlex (outer, [ app x; app (var 1); app (var 0) ]) in
      let child x y =
        Term.VFlex (inner, [ app y; app x; app (var 1); app (var 0) ])
      in
      let fn =
        Term.VLam (Term.explicit "x", { Term.env = []; body = Term.Var 0 })
      in
      let upper = Term.VLevel (0, [ (var 0, 0); (var 1, 0) ]) in
      let eq level left right =
        {
          Term.level;
          left;
          right;
          origin = 0;
          inversion = 0;
          arguments = 0;
          guarded = false;
        }
      in
      let join =
        eq 4
          (Term.VLevel
             (0, [ (var 0, 0); (child (var 2) (var 3), 0); (var 1, 0) ]))
          (parent (var 2))
      in
      let precise = eq 3 (child fn (var 2)) (var 0) in
      let total = eq 2 (parent fn) upper in
      let check expected evidence =
        core.postponed <- join :: evidence;
        Test.assert_eq ~expected
          (Metas.try_level_equation ~complete:true core 0 join);
        Test.assert_eq ~expected (Term.meta_solved core inner);
        Test.assert_eq ~expected (Term.meta_solved core outer)
      in
      check false [ precise ];
      check false [ total ];
      check false [ precise; { total with guarded = true } ];
      check false [ precise; { total with level = 3 } ];
      check false [ { precise with level = 2 }; total ];
      check false
        [
          precise;
          {
            total with
            left = Term.VFlex (outer, [ app (var 1); app fn; app (var 0) ]);
          };
        ];
      check false [ precise; { total with right = var 0 } ];
      check false [ { precise with right = var 2 }; total ];
      check false [ { precise with left = child (var 1) (var 2) }; total ];
      check true [ precise; total ]);
  let level_box core =
    let add name def =
      Term.add_global core ~name
        ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
        ~type_value:Term.set_zero def
    in
    let field = add "field" Term.Axiom in
    let datatype =
      add "Box"
        (Term.Datatype
           {
             parameters = 0;
             indices = 0;
             constructors = [||];
             record = true;
             eta = true;
             projections = [| field |];
             transport_parameters = [||];
             irrelevant = [| false |];
             positive = [||];
             defined = true;
           })
    in
    let box =
      add "box"
        (Term.Constructor
           {
             datatype;
             ordinal = 0;
             parameters = 0;
             fields = 1;
             index_fields = None;
           })
    in
    (Term.datatype_info core datatype).constructors <- [| box |];
    box
  in
  Metas_section_levels_test.register it level_box;
  it "should require two independent endpoint equations before solving a join"
    (fun () ->
      let core = Term.create () in
      let box = level_box core in
      let outer = Term.fresh_meta core in
      let section = Term.fresh_meta core in
      let level = Term.VRigid (0, []) in
      let app operand_raw = Term.EApp { Term.operand_raw } in
      let family x = Term.VFlex (section, [ app x; app level ]) in
      let join x = Term.VLevel (0, [ (family x, 0); (level, 0) ]) in
      let record operand_raw = Term.VCon (box, [ { Term.operand_raw } ]) in
      let x = record level and y = record (Term.VLevel (0, [])) in
      let equation origin left right =
        {
          Term.level = 2;
          origin;
          left;
          right;
          inversion = 0;
          arguments = 0;
          guarded = false;
        }
      in
      let eq =
        equation 0
          (join (Term.VRigid (1, [])))
          (Term.VFlex (outer, [ app level ]))
      in
      let direct = equation 1 (family x) level in
      let bound = equation 2 (join y) level in
      let other = equation 2 (join y) (family y) in
      let check expected evidence =
        core.postponed <- eq :: evidence;
        Test.assert_eq ~expected
          (Metas.try_level_equation ~complete:true core 0 eq);
        Test.assert_eq ~expected (Term.meta_solved core section);
        Test.assert_eq ~expected (Term.meta_solved core outer)
      in
      check false [ direct; bound ];
      check false [ direct; other ];
      check false [ bound; other ];
      check false [ direct; bound; { other with guarded = true } ];
      check false [ direct; bound; { other with origin = 3 } ];
      check false [ direct; bound; { other with left = join x } ];
      check false [ direct; bound; { other with right = family x } ];
      check false [ { direct with origin = 2 }; bound; other ];
      let application = { direct with level = 1 } in
      let zero = Term.VFlex (Term.fresh_meta core, []) in
      Unify.equate core 0 zero Term.zero_level;
      let duplicate =
        {
          application with
          left = Term.VLevel (0, [ (zero, 0); (family x, 0) ]);
        }
      in
      let probe expected evidence =
        let pending = eq :: evidence in
        core.postponed <- pending;
        Test.assert_eq ~expected:Unify.Fits
          (Unify.trial ~commit:false core (fun () ->
               Test.assert_eq ~expected
                 (Metas.try_level_equation ~complete:false core 0 eq);
               Test.assert_eq ~expected (Term.meta_solved core section);
               Test.assert_eq ~expected (Term.meta_solved core outer)));
        Test.require (core.postponed == pending) "discarded the equations";
        Test.assert_eq ~expected:false (Term.meta_solved core section);
        Test.assert_eq ~expected:false (Term.meta_solved core outer)
      in
      probe true [ application; duplicate ];
      probe false [ application; { duplicate with guarded = true } ];
      probe false [ application; { duplicate with left = join x } ];
      probe false [ application; { duplicate with right = Term.zero_level } ];
      probe false [ direct; { direct with origin = 2 } ];
      probe false (List.init 128 (fun _ -> application));
      let evidence = [ direct; bound; other ] in
      core.postponed <- eq :: evidence;
      Test.assert_eq ~expected:Unify.Fits
        (Unify.trial ~commit:false core (fun () ->
             Test.assert_eq ~expected:true
               (Metas.try_level_equation ~complete:true core 0 eq)));
      Test.assert_eq ~expected:false (Term.meta_solved core section);
      Test.assert_eq ~expected:false (Term.meta_solved core outer);
      check true evidence);
  it "should check a family universe using a bound on its inferred type"
    (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      let source result =
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Sigma using (Σ; _,_)
record App {i j k : Level} (F : Set i) (A : Set j)
           (B : Σ F (λ _ → A) → Set k) : Set (i ⊔ j ⊔ k) where
  field run : (f : F) (x : A) → B (f , x)
open App ⦃ ... ⦄
instance
  apply : ∀ {i j} {A : Set i} {B : Set j} → App (A → B) A (λ _ → B)
  apply .run f x = f x
  appPair : ∀ {i j k u} {X : Set i} {A : Set j}
          {B : Σ X (λ _ → A) → Set k} {P : X → Set u} →
          ⦃ App X A B ⦄ → App (Σ X P) A (λ w → B (Σ.fst (Σ.fst w) , Σ.snd w))
  appPair .run (f , p) x = run f x
postulate
  T : ∀ {i} → Set i → Set i
  project : ∀ {i} {P : Set i} → T P → P
  D : ∀ {i} → Set i → Set i
  fn : ∀ {i} {P : Set i} → Σ (D (T P) → T (D P)) (λ _ → D P)
value : ∀ {i j} {A : Set i} {B : A → Set j} → D (T (Σ A B)) → D |}
        ^ result ^ {|
value x = project (run fn x)
|}
      in
      accepts ~bare:true ~options (source "(Σ A B)");
      rejects ~bare:true ~options (source "A") "No instance of type App");
  it "should leave the level open when only proofs supply the bounds" (fun () ->
      let options = "{-# OPTIONS --erased-cubical --erasure #-}\n" in
      rejects ~bare:true ~options
        {|
open import Agda.Primitive using (Level; _⊔_)
open import Agda.Builtin.Equality using (_≡_; refl)
select : (i j : Level) {k : Level} →
         ((i ⊔ j) ⊔ k) ≡ (i ⊔ j) → (k ⊔ (j ⊔ i)) ≡ k → Level
select i j {k} _ _ = k
value : Level → Level → Level
value i j = select i j refl refl
|}
        "unsolved metavariable")
