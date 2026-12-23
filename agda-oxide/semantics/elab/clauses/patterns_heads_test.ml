let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should define pending signatures through reordered syntax holes"
    (fun () ->
      accepts
        {|infixr 0 step
syntax step x q p = x ≡⟨ p ⟩ q
step : {A : Set} (x : A) {y z : A} → y ≡ z → x ≡ y → x ≡ z
x ≡⟨ refl ⟩ p = p
proof : 1 ≡ 1
proof = 1 ≡⟨ refl ⟩ refl
|};
      let first =
        {|syntax choose x q p = x ⟨ p ⟩ q
choose : ℕ → ℕ → Bool → ℕ
x ⟨ true ⟩ y = x
|}
      in
      accepts
        (first
       ^ "choose x y false = y\nproof : choose 1 2 false ≡ 2\nproof = refl\n");
      rejects first "incomplete pattern matching";
      rejects (first ^ "x ⟨ false ⟩ y = true\n") "Bool !=< Nat";
      rejects
        {|syntax choose x q p = x ⟨ p ⟩ q
choose : ℕ → {n : ℕ} → Bool → ℕ
x ⟨ _ ⟩ {n} = n
|}
        "a syntax hole expects an explicit pattern");
  it "should bind an ordinary operator part in the arguments of a pending head"
    (fun () ->
      let prefix = {|infix 4 _⊆_
_⊆_ : ℕ → ℕ → ℕ
m ⊆ n = n
|} in
      accepts
        (prefix
       ^ {|select : ℕ → ℕ → ℕ → ℕ
select x ⊆ z with z
... | zero = ⊆
... | suc _ = x
proof : select 1 2 0 ≡ 2
proof = refl
|}
        );
      rejects
        (prefix ^ "select : ℕ → ℕ → ℕ → Bool\nselect x ⊆ z = ⊆\n")
        "Nat !=< Bool";
      rejects
        (prefix ^ "select : ℕ → ℕ → ℕ → ℕ\nselect ⊆ ⊆ z = z\n")
        "repeated pattern variable");
  it "should bind an unmatched notation part inside a pending mixfix head"
    (fun () ->
      let relation = "postulate Reveal_·_is_ : ℕ → ℕ → ℕ → Set\n" in
      let head = "⟪[_]⟫_≈:_ : ℕ → ℕ → ℕ → ℕ\n" in
      let clause = "⟪[ is ]⟫ eq ≈: t = is\n" in
      accepts
        (relation ^ head ^ clause
       ^ "proof : (⟪[ 1 ]⟫ 2 ≈: 3) ≡ 1\nproof = refl\n");
      rejects
        {|postulate
  N : Set
  _eq_ : N → N → N
  _∈ᵇ_ : N → N → N
  ⟦_⟧ : N → N
  rwBy : (N → N) → N → N → N

⟪[_]⟫_≈:_ : N → N → N → N
⟪[ is ]⟫ eq ≈: t = rwBy (_∈ᵇ ⟦_⟧ is) eq t
|}
        "could not parse this operator application";
      rejects (relation ^ head ^ "⟪[ is ]⟫ eq ≈: t = true\n") "Bool !=< Nat";
      rejects
        (relation ^ head ^ "⟪[ is ]⟫ is ≈: t = is\n")
        "repeated pattern variable";
      rejects
        (relation ^ head ^ "⟪[ Reveal x · y is z ]⟫ eq ≈: t = z\n")
        "is not a constructor";
      rejects
        ({|record R : Set where
  field Reveal_·_is_ : ℕ → ℕ → ℕ → ℕ
open R using (Reveal_·_is_)
|}
       ^ head ^ clause)
        "could not parse this operator application";
      accepts
        (relation
       ^ {|
data Box : Set where
  wrap_·_is_ : ℕ → ℕ → ℕ → Box
⟪[_]⟫_≈:_ : Box → ℕ → ℕ → ℕ
⟪[ wrap x · y is z ]⟫ eq ≈: t = z
|}
        ));
  it "should recover a constructor operator after an invalid pattern head"
    (fun () ->
      let options = "{-# OPTIONS --safe --without-K #-}\n" in
      let source pattern result =
        {|data T : Set where
  _op_ : T → T → T
  z : T
data P : T → Set where
  op : ∀ {x y} → P (x op y)
f : {t : T} → P t → T
f {t = z} ()
f {t = |}
        ^ pattern ^ "} op = " ^ result ^ "\n"
      in
      accepts ~options (source "_ op _" "z");
      accepts ~options (source "x op _" "x");
      accepts ~options (source "_op_ _ _" "z");
      accepts ~options (source "_ T.op _" "z");
      rejects ~options (source "_ op" "z") "not a constructor application";
      rejects ~options (source "_ nope _" "z") "not a constructor application";
      rejects ~options (source "x op x" "z") "repeated pattern variable";
      rejects ~options (source "_ op .z" "z") "this dot pattern";
      rejects ~options (source "_ op _" "op") "!=< T");
  it "should bind a final pattern matching the name part of a prefix operator"
    (fun () ->
      accepts
        {|postulate ∂_ : ℕ → ℕ
take : {n : ℕ} → ℕ → ℕ
take {zero} ∂ = ∂
take {suc n} ∂ = ∂
ok : take {2} 3 ≡ 3
ok = refl
|});
  it "should bind an operator part inside a projected clause head" (fun () ->
      let clauses =
        {|record R : Set where
  field
    fun : ℕ
    inv : ℕ
open R
select : ℕ → R
fun (select is) = is
inv (select is) = is
|}
      in
      accepts ("postulate Reveal_·_is_ : ℕ → ℕ → ℕ → Set\n" ^ clauses);
      let reject prefix =
        rejects (prefix ^ clauses) "could not parse this operator application"
      in
      reject "data T : Set where\n  _is_ : ℕ → ℕ → T\n";
      reject "record T : Set where\n  field _is_ : ℕ → ℕ\nopen T\n")
