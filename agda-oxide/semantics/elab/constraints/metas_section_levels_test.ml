let accepts, rejects = Source_cases.(accepts, rejects)

let register it level_box =
  it "should retry a proof with ambiguous evidence before its path is known"
    (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source proof =
        Printf.sprintf
          {|
open import Agda.Primitive renaming (Set to Type)
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
postulate
  cong : ∀ {a b} {A : Type a} {B : A → Type b} (f : (x : A) → B x) {x y : A} (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
record Str (A : Type) : Type where
  field
    ε : A
    _·_ : A → A → A
    ·Comm : (x y : A) → x · y ≡ y · x
open Str ⦃ ... ⦄
module _ (A : Type) (s : Str A) (s2 : Str (Σ A (λ _ → A))) (Q : Type) (class : Σ A (λ _ → A) → Q) where
  private instance
    _ = s
    _ = s2
  R : Σ A (λ _ → A) → Σ A (λ _ → A) → Type
  R (a , b) (c , d) = Σ A (λ k → k · (a · d) ≡ k · (b · c))
  postulate
    eq : ∀ u v → R u v → class u ≡ class v
    elim : {P : Q → Type} → ((u : Σ A (λ _ → A)) → P (class u)) → (q : Q) → P q
    op : Q → Q → Q
    inv : Q → Q
    zero : (a b : A) → op (class (a , b)) (class (b , a)) ≡ class (a · b , b · a)
  t : (u : Σ A (λ _ → A)) → class (fst u · snd u , snd u · fst u) ≡ class (ε , ε)
  t = λ (a , b) → eq _ _ (ε , cong (λ x → ε · (x · ε)) (%s))
|}
          proof
      in
      accepts ~bare:true ~options (source "·Comm _ _");
      rejects ~bare:true ~options (source "ε") "No instance");
  it "should check a section of an opened operation before its path" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let source operand =
        Printf.sprintf
          {|
open import Agda.Primitive renaming (Set to Type)
open import Agda.Primitive.Cubical renaming (primIMin to _∧_; primIMax to _∨_; primINeg to ~_)
open import Agda.Builtin.Cubical.Path
infixr 2 _≡⟨_⟩_
infix 3 _∎
postulate
  cong : ∀ {a b} {A : Type a} {B : A → Type b} (f : (x : A) → B x) {x y : A} (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)
  _≡⟨_⟩_ : ∀ {a} {A : Type a} (x : A) {y z : A} → x ≡ y → y ≡ z → x ≡ z
  _∎ : ∀ {a} {A : Type a} (x : A) → x ≡ x
  sym : ∀ {a} {A : Type a} {x y : A} → x ≡ y → y ≡ x
record IsGrp {A : Type} (nil : A) (plus : A → A → A) (neg : A → A) : Type where
  field
    inv : (x : A) → plus x (neg x) ≡ nil
record Str (A : Type) : Type where
  field
    nil : A
    plus : A → A → A
    neg : A → A
    isGrp : IsGrp nil plus neg
  open IsGrp isGrp public
record Category : Type₁ where
  infixr 9 _⋆_
  field
    ob : Type
    Hom[_,_] : ob → ob → Type
    _⋆_ : ∀ {x y z} → Hom[ x , y ] → Hom[ y , z ] → Hom[ x , z ]
module _ (C : Category) where
  open Category C
  record PreStr : Type where
    field str : (x y : ob) → Str Hom[ x , y ]
    0h = λ {x} {y} → Str.nil (str x y)
    -_ = λ {x} {y} → Str.neg (str x y)
    _+_ = λ {x} {y} → Str.plus (str x y)
    _-_ : ∀ {x y} (f g : Hom[ x , y ]) → Hom[ x , y ]
    f - g = f + (- g)
    infixr 7 _+_
    infixl 7.5 _-_
    infix 8 -_
    field
      distr : {x y z : ob} (f f' : Hom[ x , y ]) (g : Hom[ y , z ]) → (f + f') ⋆ g ≡ (f ⋆ g) + (f' ⋆ g)
record Pre : Type₁ where
  field
    cat : Category
    pre : PreStr cat
  open Category cat public
  open PreStr pre public
module M (C : Pre) where
  open Pre C
  invr = λ {x y} → Str.inv (str x y)
  postulate
    zero : ∀ {w x y} (f : Hom[ x , y ]) → 0h ⋆ f ≡ 0h {w}
    unique : ∀ {x y} {f g : Hom[ x , y ]} → f + g ≡ 0h → f ≡ g
  t : ∀ {x y z} (f : Hom[ x , y ]) (g : Hom[ y , z ]) → f ⋆ g ≡ (- f) ⋆ g
  t f g = unique (
      f ⋆ g + (- f) ⋆ g ≡⟨ sym (distr _ _ _) ⟩
      (f - f) ⋆ g ≡⟨ cong (_⋆ %s) (invr _) ⟩
      0h ⋆ g ≡⟨ zero _ ⟩
      0h ∎)
|}
          operand
      in
      accepts ~bare:true ~options (source "g");
      rejects ~bare:true ~options (source "f") "!=<");
  it "should require an exact record endpoint after solving the outer level"
    (fun () ->
      let core = Term.create () in
      let box = level_box core in
      core.call_inference <- Term.Lossy;
      Term.set_origin core 10;
      let m = Term.fresh_meta core in
      let level = Term.VRigid (0, []) and x = Term.VRigid (2, []) in
      let family value = Term.VFlex (m, Term.spine_of [ level; value ]) in
      let record operand_raw = Term.VCon (box, [ { Term.operand_raw } ]) in
      let join value = Term.VLevel (0, [ (family value, 0); (level, 0) ]) in
      let eq : Term.postponed =
        {
          level = 3;
          origin = 10;
          inversion = 0;
          arguments = 1;
          guarded = false;
          left = join x;
          right = join (record level);
        }
      in
      let alias = Term.fresh_meta core in
      let endpoint = Term.VFlex (alias, Term.spine_of [ level ]) in
      Unify.equate core 1 endpoint (family (record level));
      Test.require
        (Term.meta_solved core alias)
        "expected a solved endpoint alias";
      let evidence =
        {
          eq with
          origin = 9;
          level = 4;
          arguments = 2;
          left = endpoint;
          right = level;
        }
      in
      let probe expected (q : Term.postponed) pending =
        core.postponed <- pending;
        Test.assert_eq ~expected
          (Metas.try_level_equation ~complete:true core 0 q);
        Test.assert_eq ~expected (Term.meta_solved core m)
      in
      probe false eq [];
      probe false eq [ { evidence with guarded = true } ];
      probe false eq [ { evidence with origin = 10 } ];
      probe false eq [ { evidence with left = join (record level) } ];
      probe false eq [ { evidence with right = Term.VRigid (1, []) } ];
      probe false { eq with right = join (record Term.zero_level) } [ evidence ];
      probe false { eq with left = join (Term.VRigid (1, [])) } [ evidence ];
      probe false eq
        (List.init 128 (fun _ -> { evidence with guarded = true })
        @ [ evidence ]);
      core.call_inference <- Term.Unique;
      probe false eq [ evidence ];
      core.call_inference <- Term.Lossy;
      probe true eq [ evidence ];
      Test.assert_eq ~expected:level (Eval.force core (family x));
      Test.assert_eq ~expected:None (Unify.retry core);
      Test.assert_eq ~expected:[] core.postponed);
  it "should retry a bounded section only with an independent record equality"
    (fun () ->
      let check eval_mode =
        let core = Term.create ~eval_mode () in
        let box = level_box core in
        core.call_inference <- Term.Lossy;
        Term.set_origin core 10;
        let m = Term.fresh_meta core in
        let level = Term.VRigid (0, []) and x = Term.VRigid (2, []) in
        let family value = Term.VFlex (m, Term.spine_of [ level; value ]) in
        let record = Term.VCon (box, [ { Term.operand_raw = level } ]) in
        let alias = Term.fresh_meta core in
        let endpoint = Term.VFlex (alias, Term.spine_of [ level ]) in
        Unify.equate core 1 endpoint level;
        let bound : Term.postponed =
          {
            level = 3;
            arguments = 1;
            origin = 10;
            guarded = false;
            inversion = 0;
            left = Term.VLevel (0, [ (family x, 0); (level, 0) ]);
            right = level;
          }
        in
        let exact =
          {
            bound with
            level = 4;
            origin = 9;
            arguments = 2;
            left = family record;
            right = endpoint;
          }
        in
        let probe expected pending =
          core.postponed <- pending;
          Test.assert_eq ~expected (Metas.settle_section_levels core);
          Test.assert_eq ~expected (Term.meta_solved core m);
          Test.require
            (core.postponed == pending)
            "discarded a postponed equation"
        in
        probe false [ bound ];
        probe false [ exact ];
        probe false [ bound; { exact with origin = 10 } ];
        probe false [ bound; { exact with guarded = true } ];
        probe false [ bound; { exact with left = family x } ];
        probe false
          [
            bound;
            {
              exact with
              right = Term.VFlex (alias, Term.spine_of [ Term.VRigid (1, []) ]);
            };
          ];
        probe false
          [
            bound;
            {
              exact with
              left = Term.VLevel (0, [ (family record, 0); (level, 0) ]);
            };
          ];
        probe false (List.init 128 (fun _ -> bound) @ [ exact ]);
        core.call_inference <- Term.Unique;
        probe false [ bound; exact ];
        core.call_inference <- Term.Lossy;
        probe true [ exact; bound ];
        Test.assert_eq ~expected:level (Eval.force core (family x));
        Test.assert_eq ~expected:None (Unify.retry core);
        Test.assert_eq ~expected:[] core.postponed
      in
      List.iter check
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ]);
  it "should check the whole builder call before committing its section level"
    (fun () ->
      let check eval_mode unused reverse =
        let core = Term.create ~eval_mode () in
        core.call_inference <- Term.Lossy;
        core.retain_calls <- true;
        let box = level_box core in
        let ty = Term.Def (Term.constructor_info core box).datatype in
        let arrow a b = Term.Pi (Term.explicit "_", a, b) in
        let level = Term.Def Term.level_type in
        let build =
          let type_ = arrow level (arrow level (arrow ty (arrow level ty))) in
          let result =
            Term.App
              ( Term.Con box,
                Term.App
                  (Term.App (Term.Def Term.level_max, Term.Var 2), Term.Var 0)
              )
          in
          let result =
            if unused then Term.App (Term.Con box, Term.Var 0) else result
          in
          let tree =
            Term.Bind (Term.Bind (Term.Bind (Term.Bind (Term.Body result))))
          in
          Term.add_global core ~name:"build" ~type_
            ~type_value:(Eval.eval core [] type_)
            (Term.Function { tree = Some tree; constant = None; builtin = None })
        in
        core.scope.completed_globals <- Term.global_count core;
        Term.set_origin core 10;
        let i = Term.VRigid (0, [])
        and j = Term.VRigid (1, [])
        and x = Term.VRigid (2, []) in
        let record operand_raw = Term.VCon (box, [ { Term.operand_raw } ]) in
        let call n a b =
          let args = [ i; n; a; b ] in
          Term.VCall
            ( build,
              Term.spine_of args,
              Eval.force core (Eval.apply_global core build args) )
        in
        let argument = call i (record i) i in
        let m = Term.fresh_meta core in
        let section v = Term.VFlex (m, Term.spine_of [ i; j; v ]) in
        let join v = Term.VLevel (0, [ (i, 0); (section v, 0) ]) in
        let alias value =
          let v = Term.VFlex (Term.fresh_meta core, Term.spine_of [ i; j ]) in
          Unify.equate core 2 v value;
          v
        in
        let a = alias (section argument) in
        let eq : Term.postponed =
          {
            level = 3;
            arguments = 1;
            inversion = 0;
            guarded = false;
            origin = 10;
            left = join x;
            right = join argument;
          }
        in
        let witness v =
          {
            eq with
            origin = 9;
            level = 2;
            left = call a argument i;
            right = alias (call i argument v);
          }
        in
        let ok = witness i and bad = witness j in
        let probe expected pending =
          core.postponed <- pending;
          Test.assert_eq ~expected (Metas.settle_section_levels core);
          Test.assert_eq ~expected (Term.meta_solved core m);
          Test.require (core.postponed == pending) "lost a builder equation"
        in
        probe false [ eq ];
        probe false [ eq; bad ];
        probe false [ eq; { ok with guarded = true } ];
        probe false [ eq; { ok with origin = 10 } ];
        probe false [ eq; { ok with left = call i argument i } ];
        probe false [ eq; { ok with right = alias (call j argument i) } ];
        probe false (eq :: ok :: List.init 511 (fun _ -> ok));
        (* Solve independent sections before ordinary retry can
           consume their witnesses, in either queue order. *)
        Term.set_origin core 11;
        let other = Term.fresh_meta core in
        let family v = Term.VFlex (other, Term.spine_of [ i; j; v ]) in
        let bound =
          {
            eq with
            origin = 11;
            left = Term.VLevel (0, [ (family x, 0); (i, 0) ]);
            right = i;
          }
        in
        let exact =
          { bound with origin = 12; left = family (record i); right = alias i }
        in
        let pending =
          if reverse then [ bound; exact; eq; ok ] else [ eq; ok; bound; exact ]
        in
        core.postponed <- pending;
        Test.assert_eq ~expected:true (Metas.settle_section_levels core);
        Test.assert_eq ~expected:(not unused) (Term.meta_solved core m);
        Test.assert_eq ~expected:true (Term.meta_solved core other);
        Test.require (core.postponed == pending) "lost the endpoint";
        Test.assert_eq ~expected:i (Eval.force core (family x));
        if not unused then (
          Test.assert_eq ~expected:i (Eval.force core (section x));
          Test.assert_eq ~expected:None (Unify.retry core);
          Test.assert_eq ~expected:[] core.postponed)
      in
      List.iter
        (fun mode ->
          check mode true false;
          check mode false true;
          check mode false false)
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ])
