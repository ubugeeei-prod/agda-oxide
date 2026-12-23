let assert_eq, equal_string = Test.(assert_eq, equal_string)
let collect, context, text = Goal_display_test.(collect, context, text)

let register it =
  it "should print Cubical goals as Agda does, with their boundaries" (fun () ->
      (* Pinned Agda 2.8.0's Cmd_goal_type_context on the same source gives
         these types, contexts and boundaries. *)
      let result =
        collect
          "{-# OPTIONS --cubical #-}\n\
           open import Agda.Primitive using (Level)\n\
           open import Agda.Builtin.Cubical.Path using (_≡_; PathP)\n\
           open import Agda.Primitive.Cubical using (I)\n\
           sym' : {ℓ : Level} {A : Set ℓ} {x y : A} → x ≡ y → y ≡ x\n\
           sym' p i = {! !}\n\
           cong' : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y\n\
           cong' f p = {! !}\n\
           dep : {A : Set} {B : A → Set} (f : (a : A) → B a) {x y : A}\n\
          \  (p : x ≡ y) → PathP (λ i → B (p i)) (f x) (f y)\n\
           dep f p = {! !}\n"
      in
      match result.goals with
      | [ sym; cong; dep ] ->
          equal_string ~expected:"A" (text sym.type_);
          assert_eq
            ~expected:
              [
                ("ℓ", "Level", None);
                ("A", "Set ℓ", None);
                ("x", "A", None);
                ("y", "A", None);
                ("p", "x ≡ y", None);
                ("i", "I", None);
              ]
            (context sym);
          assert_eq
            ~expected:[ "i = i0 ⊢ y"; "i = i1 ⊢ x" ]
            (List.map text sym.boundary);
          (* Later goals are reached although the first one's boundary
             equations cannot be solved while it is open. *)
          equal_string ~expected:"f x ≡ f y" (text cong.type_);
          equal_string ~expected:"PathP (λ i → B (p i)) (f x) (f y)"
            (text dep.type_)
      | _ -> Test.fail "expected three goals")
