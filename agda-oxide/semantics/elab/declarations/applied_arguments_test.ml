let accepts, prelude, rejects = Source_cases.(accepts, prelude, rejects)

let register it =
  it "should retain a family call across two module applications" (fun () ->
      let library =
        {|{-# OPTIONS --safe --without-K #-}
module Library where
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
Ω = Σ Set (λ _ → Nat)
holds : Ω → Set
holds (P , _) = P
module Section (A : Set) where
  rec : {P : Ω} → (A → holds P) → A → holds P
  rec f x = f x
module Export (B : Set) where
  open Section B public
|}
      in
      let modules = [ ("Library", library) ] in
      let source options argument =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K %s #-}
module test where
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Library
open Export Nat
example : (Q : Ω) → (Nat → holds Q) → Nat → holds Q
example Q f x = rec %s f x
|}
          options argument
      in
      let lossy = "--lossy-unification" in
      accepts ~bare:true ~modules (source lossy "");
      accepts ~bare:true ~modules (source "" "{Q}");
      rejects ~bare:true ~modules (source "" "") "unsolved metavariable";
      rejects ~bare:true ~modules (source lossy "{Nat , zero}") "!=<");
  it "should unfold a type whose dropped arguments are expensive to name"
    (fun () ->
      let st = Term.create () in
      st.call_inference <- Term.Unique;
      st.retain_calls <- true;
      let x = Term.explicit "x" in
      let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let type_ = Term.Pi (x, set, set) in
      let drop =
        Term.add_global st ~name:"drop" ~type_
          ~type_value:(Eval.eval st [] type_)
          (Term.Function
             {
               Term.tree = Some (Term.Bind (Term.Body set));
               constant = None;
               builtin = None;
             })
      in
      st.scope.completed_globals <- Term.global_count st;
      let rec tree depth =
        if depth = 0 then
          (* Reading a function back evaluates its body. *)
          Eval.eval st [] (Term.Lam (x, Term.App (Term.Def drop, Term.Var 0)))
        else
          (* Build both sides so that readback cannot share them. *)
          Term.VRigid (0, Term.spine_of [ tree (depth - 1); tree (depth - 1) ])
      in
      let read argument =
        let spine = Term.spine_of [ argument ] in
        let call = Term.VCall (drop, spine, Eval.eval st [] set) in
        let before = st.fuel in
        let term = Applied_modules.named_type st 1 call in
        (term, before - st.fuel)
      in
      let small, _ = read (Term.VRigid (0, [])) in
      Test.assert_eq ~expected:(Term.App (Term.Def drop, Term.Var 0)) small;
      let large, cost = read (tree 17) in
      Test.assert_eq ~expected:set large;
      Test.require (cost >= Applied_modules.named_steps) "named a large type";
      Test.require
        (cost < 2 * Applied_modules.named_steps)
        "spent more than one attempt";
      Test.assert_eq ~expected:0 st.depth;
      st.fuel <- 100;
      Test.assert_eq ~expected:true
        (match read (tree 17) with
        | _ -> false
        | exception Term.Resource_exhausted Term.Steps -> true));
  it "should keep a declared type only when reading it back runs out" (fun () ->
      let st = Term.create () in
      let x = Term.explicit "x" in
      let set = Term.Sort (Term.Universe (Term.Def Term.level_zero)) in
      let id name =
        Term.add_global st ~name ~type_:set ~type_value:(Eval.eval st [] set)
          Term.Axiom
      in
      let family = Term.Def (id "family") and argument = Term.Def (id "a") in
      let body index = Term.App (family, Term.Var index) in
      (* The member takes [x] from the module and one more parameter. *)
      let declared = Term.Pi (x, set, Term.Pi (x, set, body 1)) in
      let kept = Term.Pi (x, set, Term.App (family, argument)) in
      let attempts = ref 0 in
      let read steps arguments =
        attempts := 0;
        Applied_modules.read_type st
          (lazy arguments)
          ~count:1 ~declared
          (fun () ->
            incr attempts;
            Term.charge st steps;
            set)
      in
      let limit = Applied_modules.readback_steps in
      Test.assert_eq ~expected:set (read limit (Some [| argument |]));
      Test.assert_eq ~expected:kept (read (limit + 1) (Some [| argument |]));
      Test.equal_int ~expected:1 !attempts;
      (* A variable argument crosses the binder of the other parameter. *)
      Test.assert_eq
        ~expected:(Term.Pi (x, set, body 1))
        (read (limit + 1) (Some [| Term.Var 0 |]));
      (* Without arguments that can be kept, the type is read back anyway. *)
      Test.assert_eq ~expected:set (read (limit + 1) None);
      Test.equal_int ~expected:2 !attempts);
  Applied_sections_test.register it;
  it "should check erased modules and aliases under fatal warnings" (fun () ->
      let options = "{-# OPTIONS --safe --erasure -Werror #-}\n" in
      let declarations =
        {|
module Demo where
module @0 _ where
  secret : Set₁
  secret = Set
module P (X : Set₁) where
  Y = X
module @erased Q (@0 X : Set₁) = P X
|}
      in
      List.iter
        (fun rhs ->
          let value = "a : Set₁\na = " ^ rhs ^ "\n" in
          accepts ~bare:true ~options (declarations ^ "@0 " ^ value);
          rejects ~bare:true ~options (declarations ^ value)
            "[DefinitionIsErased]")
        [ "secret"; "Q.Y Set" ]);
  let options = "{-# OPTIONS --erasure #-}\n" in
  it "should keep explicit and inferred members of erased modules erased"
    (fun () ->
      let declarations =
        {|
module @0 M where
  f : @0 ℕ → ℕ
  f n = n
  v = 1
  data D : Set where
    c : D
  record R : Set where
    constructor mk
    field x : ℕ
open M
|}
      in
      List.iter
        (fun value ->
          accepts ~options (declarations ^ "@0 " ^ value);
          rejects ~options (declarations ^ value) "[DefinitionIsErased]")
        [
          "a : ℕ\na = f 1\n";
          "a : ℕ\na = v\n";
          "a : D\na = c\n";
          "a : Set\na = D\n";
          "a : R\na = mk 1\n";
          "a : R → ℕ\na r = R.x r\n";
        ];
      let literal = "a : R\na = record { x = 1 }\n" in
      accepts ~options (declarations ^ "@0 " ^ literal);
      rejects ~options (declarations ^ literal) "[RecordIsErased]";
      rejects declarations "[AttributeKindNotEnabled]");
  it "should keep an irrelevant module member in irrelevant positions"
    (fun () ->
      let declarations =
        {|
module M (n : ℕ) where
  .hidden : ℕ
  hidden = n
module Applied = M 2
read : .ℕ → ℕ
read _ = 3
ok : read Applied.hidden ≡ 3
ok = refl
|}
      in
      accepts declarations;
      rejects
        (declarations ^ "bad : ℕ\nbad = Applied.hidden\n")
        "is declared irrelevant");
  it "should preserve erasure when applying a parameterized module" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|module M (b : Bool) where
  @0 hidden : Bool
  hidden = b
  visible : Bool
  visible = b
module Applied = M true
|}
      in
      accepts ~options
        (declarations
       ^ {|@0 useHidden : Bool
useHidden = Applied.hidden
useVisible : Bool
useVisible = Applied.visible
|}
        );
      rejects ~options
        (declarations ^ "bad : Bool\nbad = Applied.hidden\n")
        "[DefinitionIsErased] Identifier Applied.hidden");
  it "should erase module members copied inside an erased definition" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let declarations =
        {|module M (b : Bool) where
  module Inner where
    visible : Bool
    visible = b
@0 T : @0 Bool → Set
T b = Bool
  module T where
    module N = M b
|}
      in
      accepts ~options
        (declarations ^ "@0 good : @0 Bool → Bool\ngood = T.N.Inner.visible\n");
      rejects ~options
        (declarations ^ "bad : @0 Bool → Bool\nbad = T.N.Inner.visible\n")
        "[DefinitionIsErased] Identifier T.N.Inner.visible");
  it "should preserve erasure when copying record fields as instance arguments"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      rejects ~options
        {|record R : Set where
  field @0 hidden : Bool
module Applied = R {{...}}
bad : {{r : R}} → Bool
bad = Applied.hidden
|}
        "[DefinitionIsErased] Identifier Applied.hidden");
  it "should hide the captured parameters of an instance projection" (fun () ->
      let source relation =
        {|
open import Agda.Builtin.Equality using (_≡_)

module _ (G : Set) where
  module _ (X : Set) where
    record Action : Set where
      infixl 5 _·_
      field _·_ : G → X → X
    open Action ⦃...⦄ public using (_·_)

    record Space : Set where
      field ⦃ act ⦄ : Action
    open Space ⦃...⦄ public using (act)

  module Abilities (X Y : Set) ⦃ _ : Space X ⦄ ⦃ _ : Space Y ⦄ where
    record Hom : Set where
      field
        F : X → Y
        equivariant : ∀ {g : G} {x : X} → |}
        ^ relation ^ "\n"
      in
      let options = "{-# OPTIONS --safe #-}\n" in
      accepts ~bare:true ~options (source "F (g · x) ≡ g · F x");
      accepts ~bare:true ~options
        (source "F (_·_ {X = X} g x) ≡ _·_ {X = Y} g (F x)");
      rejects ~bare:true ~options
        (source "F (_·_ X g x) ≡ _·_ Y g (F x)")
        "Set !=< G");
  Applied_instances_test.register it;
  it "should infer local module arguments from their use" (fun () ->
      let declarations =
        {|
module Identity (A : Set) (impl : A → A) where
  run : A → A
  run = impl
|}
      in
      accepts
        (declarations
       ^ {|
natural : ℕ → ℕ
natural = run
  where open Identity _ (λ x → x)

computed : natural 7 ≡ 7
computed = refl
|}
        );
      rejects
        (declarations
       ^ {|
constant : ℕ
constant = 0
  where open Identity _ (λ x → x)
|})
        "unsolved metavariable")
