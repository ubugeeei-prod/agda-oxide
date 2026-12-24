let accepts, rejects = Source_cases.(accepts, rejects)

let register ~without_k it =
  it "should respect reflected visibility inside an instance block" (fun () ->
      let source visibility result =
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using (Arg; arg; arg-info; instance′; visible; modality; relevant; quantity-ω; bindTC; quoteTC; declareDef; defineFun; clause; lit; nat)
wrap : {A : Set} → A → Arg A
wrap = arg (arg-info |}
        ^ visibility
        ^ {| (modality relevant quantity-ω))
instance
  unquoteDecl generated = bindTC (quoteTC Nat) λ t →
    bindTC (declareDef (wrap generated) t) λ _ →
    defineFun generated (clause [] [] (lit (nat 7)) ∷ [])
choose : {{n : Nat}} → Nat
choose {{n}} = n
ok : choose ≡ |}
        ^ result ^ {|
ok = refl
|}
      in
      accepts ~bare:true (source "instance′" "7");
      rejects ~bare:true (source "instance′" "8") "!=<";
      rejects ~bare:true (source "visible" "7") "No instance of type");
  it "should keep opaque instances sealed with overlap pragmas" (fun () ->
      let check visibility =
        let source pragma =
          Printf.sprintf
            {|instance opaque%s
  selected : ℕ
  selected = zero
  {-# %s selected #-}
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
law : read ≡ selected
law = refl
|}
            visibility pragma
        in
        List.iter
          (fun p -> accepts ~options:without_k (source p))
          [ "INCOHERENT"; "OVERLAPPING"; "OVERLAPPABLE"; "OVERLAPS" ];
        let reject = rejects ~options:without_k in
        reject (source "INCOHERENT" ^ "bad : read ≡ zero\nbad = refl\n") "!=";
        reject (source "INLINE") "this declaration in an instance block"
      in
      List.iter check [ ""; " private" ]);
  it "should stop instance marking at a module and resume after it" (fun () ->
      let read = "read : ⦃ ℕ ⦄ → ℕ\nread ⦃ n ⦄ = n\n" in
      accepts ~options:without_k
        (read
       ^ {|
pick : ⦃ Bool ⦄ → Bool
pick ⦃ b ⦄ = b
instance
  module _ where
    plain : ℕ
    plain = zero
    inferred = plain
  module _ where instance
    chosen : Bool
    chosen = true
  outer : ℕ
  outer = suc inferred
law : read ≡ suc zero
law = refl
nested : pick ≡ true
nested = refl
|}
        );
      let module_body body =
        read ^ "instance\n  marker : Bool\n  marker = true\n  module _ where\n"
        ^ body ^ "\nbad : ℕ\nbad = read\n"
      in
      List.iter
        (fun body ->
          rejects ~options:without_k (module_body body) "No instance of type")
        [ "    n : ℕ\n    n = zero"; "    n = zero" ];
      rejects ~options:without_k
        (module_body "    n : ℕ\n    n = true")
        "Bool !=< Nat");
  it "should respect private modules inside instance blocks" (fun () ->
      let source =
        {|
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
module Parent where
  instance
    private module Hidden where
      n : ℕ
      n = zero
    first : ℕ
    first = suc Hidden.n
law : read ≡ suc zero
law = refl
|}
      in
      accepts ~options:without_k source;
      rejects ~options:without_k
        (source ^ "bad : ℕ\nbad = Parent.Hidden.n\n")
        "not in scope: Parent.Hidden.n");
  it "should use an instance of a where block in its later siblings" (fun () ->
      let source instances =
        Printf.sprintf
          {|
data Flag : Set where
  on : ⦃ n : ℕ ⦄ → Flag
data At : Flag → Set where
  on : ⦃ n : ℕ ⦄ → At on
number : ∀ {f} → At f → ℕ
number (on ⦃ n ⦄) = n
next : ∀ {f} → At f → ℕ
next (on ⦃ n ⦄) = suc n
f : ∀ {b} (x : At b) → At (on ⦃ number x ⦄)
f x = g
  where
  instance
%s    g : At (on ⦃ number x ⦄)
    g = on
|}
          instances
      in
      accepts ~options:without_k (source "    h : ℕ\n    h = number x\n");
      accepts ~options:without_k
        (source "    h : ⦃ At (on ⦃ number x ⦄) ⦄ → ℕ\n    h ⦃ q ⦄ = number q\n");
      rejects ~options:without_k (source "") "No instance of type";
      (* The comparison waits for [g], and then fails. *)
      rejects ~options:without_k
        (source "    h : ⦃ At (on ⦃ number x ⦄) ⦄ → ℕ\n    h ⦃ q ⦄ = next q\n")
        "!=";
      rejects ~options:without_k (source "    h : ℕ\n    h = zero\n") "!=";
      rejects ~options:without_k
        {|
it : ⦃ ℕ ⦄ → ℕ
it ⦃ n ⦄ = n
f : ℕ
f = g
  where
  instance
    g : ℕ
    g = it
|}
        "termination");
  it "should make an inferred instance available only to later siblings"
    (fun () ->
      let source =
        {|
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
data Wrap : Set where
  wrap : ℕ → Wrap
instance
|}
      in
      let first = "  first = suc zero\n"
      and second = "  second = wrap read\n" in
      accepts ~options:without_k
        (source ^ first ^ second
       ^ "law : second ≡ wrap (suc zero)\nlaw = refl\n");
      rejects ~options:without_k (source ^ second ^ first) "No instance of type")
