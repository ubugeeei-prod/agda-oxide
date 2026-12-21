let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "notations" @@ fun it ->
  let sigma =
    "open import Agda.Builtin.Sigma using (Σ; _,_)\n\
     infix 2 Σ-syntax\n\
     Σ-syntax : (A : Set) → (A → Set) → Set\n\
     Σ-syntax = Σ\n\
     syntax Σ-syntax A (λ x → B) = Σ[ x ∈ A ] B\n"
  in
  it "should scope a notation binder over the whole pair and its fields"
    (fun () ->
      let pair =
        sigma
        ^ "open import Agda.Builtin.Sigma using (fst; snd)\n\
           Pair = Σ ℕ (λ _ → ℕ)\n"
      in
      let witness projection =
        pair ^ "test : Σ[ p@(x , _) ∈ Pair ] " ^ projection
        ^ " p ≡ x\ntest = (0 , 1) , refl\n"
      in
      accepts (witness "fst");
      rejects (witness "snd") "!=<";
      rejects (witness "fst" ^ "bad = p\n") "not in scope: p";
      rejects (witness "fst" ^ "bad = x\n") "not in scope: x");
  it "should ensure that a syntax declaration gives a name a notation"
    (fun () ->
      (* A hole that the declaration puts under a λ binds its name in the hole
     it is bound in. *)
      accepts
        (sigma
       ^ {|
two : Σ[ n ∈ ℕ ] n ≡ 2
two = 2 , refl
nested : Σ[ m ∈ ℕ ] Σ[ n ∈ ℕ ] m + n ≡ 3
nested = 1 , 2 , refl
_×_ : Set → Set → Set
A × B = Σ[ x ∈ A ] B
|}
        );
      rejects (sigma ^ "bad : Σ[ n ∈ ℕ ] n ≡ 2\nbad = 3 , refl\n") "!=<";
      (* The bound name is not in scope in the other holes. *)
      rejects (sigma ^ "bad : Set\nbad = Σ[ n ∈ n ≡ 2 ] ℕ\n") "not in scope: n";
      rejects
        (sigma ^ "bad : Set\nbad = Σ[ 1 + 1 ∈ ℕ ] ℕ\n")
        "a name is expected";
      (* Holes may stand outside the parts, and the notation has the fixity of
     its name. *)
      accepts
        {|
trans : {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q
infixr 2 step
step : {A : Set} (x : A) {y z : A} → y ≡ z → x ≡ y → x ≡ z
step x q p = trans p q
syntax step x q p = x ≡⟨ p ⟩ q
infix 3 _∎
_∎ : {A : Set} (x : A) → x ≡ x
x ∎ = refl
chain : 1 + 1 ≡ 2
chain = 1 + 1 ≡⟨ refl ⟩ 2 ≡⟨ refl ⟩ 2 ∎
|});
  it "should distinguish adjacent binding holes from expression holes"
    (fun () ->
      let declarations =
        {|
one : (I : Set) → (I → Set) → Set
one I P = (x : I) → P x
two : (I : Set) → (I → I → Set) → Set
two I P = (x y : I) → P x y
three : (I : Set) → (I → I → I → Set) → Set
three I P = (x y z : I) → P x y z
infixr -1 one two three
syntax one I (λ x → P) = all x ∈ I , P
syntax two I (λ x y → P) = all x y ∈ I , P
syntax three I (λ x y z → P) = all x y z ∈ I , P
|}
      in
      accepts
        (declarations
       ^ {|
a : all x ∈ ℕ , x ≡ x
a x = refl
b : (all x y ∈ ℕ , x ≡ y) ≡ ((x y : ℕ) → x ≡ y)
b = refl
c : all x y z ∈ ℕ , x + y + z ≡ x + y + z
c x y z = refl
|}
        );
      rejects (declarations ^ "a : all x y ∈ ℕ , x ≡ y\na x y = refl\n") "!=<";
      rejects
        (declarations ^ "a : all x y ∈ y , x ≡ y\na x y = refl\n")
        "not in scope: y";
      rejects
        "f : ℕ → (ℕ → ℕ → ℕ) → ℕ\n\
         f x g = g x x\n\
         syntax f a (λ i j → b) = choose a i j b\n"
        "a notation needs a name part");
  it "should let several syntax binders be anonymous" (fun () ->
      let select binders =
        "module Select where\n\
         open import Agda.Builtin.Bool using (Bool; true; false)\n\
         open import Agda.Builtin.Unit using (⊤; tt)\n\
         select : {A : Set} → Bool → (⊤ → A) → (⊤ → A) → A\n\
         select true x y = x tt\n\
         select false x y = y tt\n\
         syntax select b " ^ binders ^ " = when b then x else y\n"
      in
      let use =
        "open import Select\n\
         open import Agda.Builtin.Bool using (true; false)\n\
         a : (when true then 1 else 2) ≡ 1\n\
         a = refl\n\
         b : (when false then 1 else 2) ≡ 2\n\
         b = refl\n"
      in
      (* The plan marks a binder written [_] without its token, so the
         importing module can use the notation. *)
      accepts ~modules:[ ("Select", select "(λ _ → x) (λ _ → y)") ] use;
      rejects
        ~modules:[ ("Select", select "(λ z → x) (λ z → y)") ]
        use "this name is used for two holes");
  it "should install later syntax when its signature enters scope" (fun () ->
      let target = "allNat : (ℕ → Set) → Set\nallNat P = (x : ℕ) → P x\n" in
      let syntax =
        "infixr -1 allNat\nsyntax allNat (λ x → P) = every x , P\n"
      in
      let use value = "ok : every x , x ≡ " ^ value ^ "\nok x = refl\n" in
      accepts (target ^ use "x" ^ syntax);
      rejects (target ^ use "0" ^ syntax) "!=<";
      rejects (use "x" ^ target ^ syntax) "not in scope");
  it "should bind record patterns only in the body of a syntax hole" (fun () ->
      let pair = "Σ ℕ (λ _ → ℕ)" in
      let family pattern domain body =
        sigma ^ "both : Σ[ (" ^ pattern ^ ") ∈ (" ^ domain ^ ") ] " ^ body
        ^ "\n"
      in
      let equal = family "m , n" pair "m ≡ n" in
      accepts (equal ^ "both = (2 , 2) , refl\n");
      accepts (family "p" pair "p ≡ p" ^ "both = (2 , 3) , refl\n");
      rejects (equal ^ "both = (2 , 3) , refl\n") "!=<";
      rejects
        (family "m , m" pair "m ≡ m" ^ "both = (2 , 2) , refl\n")
        "repeated pattern variable";
      rejects
        (family "suc m" "ℕ" "m ≡ m" ^ "both = 2 , refl\n")
        "a pattern binder needs the constructor of a record with eta";
      rejects
        (family "m , n" "Σ ℕ (λ _ → m ≡ m)" "m ≡ n" ^ "both = (2 , 2) , refl\n")
        "not in scope: m");
  it "should let a syntax binder shadow an operator part in its body" (fun () ->
      let prefix = "∂_ : ℕ → ℕ\n∂ n = suc n\n" in
      let box domain =
        sigma ^ prefix ^ "box : Σ[ a ∈ ℕ ] Σ[ ∂ ∈ " ^ domain ^ " ] (a ≡ ∂)\n"
      in
      accepts (box "ℕ" ^ "box = 2 , 2 , refl\nafter : ∂ 2 ≡ 3\nafter = refl\n");
      rejects (box "ℕ" ^ "box = 2 , 3 , refl\n") "!=<";
      rejects (box "∂" ^ "box = 2 , 2 , refl\n") "could not parse";
      rejects
        (prefix
       ^ {|
take : ℕ → ℕ → ℕ
take x y = x
syntax take x y = choose[ x ] y
test : ℕ
test = choose[ ∂ ] 2
|}
        )
        "could not parse");
  it "should check both endpoints of a path introduced by a syntax binder"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let notation =
        {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

through : (x y : Nat) → x ≡ y → x ≡ y
through x y p = p
syntax through x y (λ i → body) = x via[ i ] body to y
|}
      in
      accepts ~options ~bare:true
        (notation
       ^ {|
copy : (x y : Nat) → x ≡ y → x ≡ y
copy x y p = x via[ i ] p i to y
|}
        );
      let wrong body =
        notation ^ "bad : 0 ≡ 1\nbad = 0 via[ i ] " ^ body ^ " to 1\n"
      in
      rejects ~options ~bare:true (wrong "1") "1 != 0 of type Nat";
      rejects ~options ~bare:true (wrong "0") "0 != 1 of type Nat");
  it "should keep the visibility and label of a syntax hole" (fun () ->
      let example domain argument =
        "f : " ^ domain ^ " → (A → A) → A → A\nf g x = g x\nsyntax f "
        ^ argument
        ^ {| (λ x → h) = def[ x ∶ T ] h
test : (def[ n ∶ ℕ ] suc n) 0 ≡ 1
test = refl
|}
      in
      accepts (example "{A : Set}" "{A = T}");
      accepts (example "{A : Set}" "{T}");
      accepts (example "⦃ A : Set ⦄" "⦃ A = T ⦄");
      rejects (example "{A : Set}" "{B = T}") "unexpected hidden argument";
      accepts
        {|
f : {g : ℕ → ℕ} → ℕ → ℕ
f {g} x = g x
syntax f {g = λ x → h} = def[ x ] h
test : (def[ n ] suc n) 0 ≡ 1
test = refl
|});
  it "should ensure that a notation must fit its name" (fun () ->
      let declared notation =
        "f : ℕ → ℕ → ℕ\nf m n = m + n\n" ^ notation ^ "\n"
      in
      accepts (declared "syntax f m n = m ⊞ n" ^ "a : 1 ⊞ 2 ≡ 3\na = refl\n");
      (* The holes are filled in the order of the name's arguments, not in the
     order of the notation. *)
      accepts
        ("g : ℕ → List ℕ → List ℕ\ng n xs = n ∷ xs\nsyntax g n xs = xs ◂ n\n"
       ^ "a : ([] ◂ 1) ≡ 1 ∷ []\na = refl\n");
      rejects (declared "syntax h m n = m ⊞ n") "not in scope: h";
      rejects
        (declared "syntax f m n = m ⊞")
        "the notation does not mention this hole";
      rejects (declared "syntax f m n = m ⊞ n ⊞ m") "this hole occurs twice";
      rejects
        (declared "syntax f m m = m ⊞ m")
        "this name is used for two holes";
      rejects (declared "syntax f m n = m n") "a notation needs a name part";
      let double = declared "syntax f m n = m ⊞ ⊞ n" in
      accepts (double ^ "ok : 1 ⊞ ⊞ 2 ≡ 3\nok = refl\n");
      rejects (double ^ "bad : ℕ\nbad = 1 ⊞ 2\n") "could not parse";
      (* A name takes one syntax declaration. *)
      rejects
        (declared "syntax f m n = m ⊞ n\nsyntax f m n = m ⊠ n")
        "multiple fixity or syntax declarations for f";
      (* It is for a name without holes. *)
      rejects "_⊕_ : ℕ → ℕ → ℕ\nm ⊕ n = m\nsyntax _⊕_ m n = m ⊞ n\n"
        "syntax declarations are allowed only for simple names (without holes)");
  it "should ensure that a notation has no sections" (fun () ->
      let declared = "f : ℕ → ℕ → ℕ\nf m n = m + n\nsyntax f m n = m ⊞ n\n" in
      (* Only an operator's own name has sections. *)
      accepts "g : ℕ → ℕ\ng = _+ 1\nh : ℕ → ℕ → ℕ\nh = _+_\n";
      accepts (declared ^ "g : ℕ → ℕ\ng = λ m → m ⊞ 1\n");
      rejects (declared ^ "g : ℕ → ℕ\ng = _⊞ 1\n") "not in scope: _⊞";
      rejects (declared ^ "g : ℕ → ℕ\ng = 1 ⊞_\n") "is not a function type";
      rejects
        (declared ^ "g : ℕ → ℕ → ℕ\ng = _⊞_\n")
        "a notation can only be used with all of its parts");
  it "should ensure that a notation is imported with its name" (fun () ->
      let library =
        ( "Lib",
          "module Lib where\n\
           open import Agda.Builtin.Nat using (_+_) renaming (Nat to ℕ)\n\
           infixl 6 plus\n\
           plus : ℕ → ℕ → ℕ\n\
           plus m n = m + n\n\
           syntax plus m n = m ⊞ n\n\
           other : ℕ\n\
           other = 0\n" )
      in
      let modules = [ library ] in
      accepts ~modules "open import Lib\na : 1 ⊞ 2 ⊞ 3 ≡ 6\na = refl\n";
      accepts ~modules "open import Lib using (plus)\na : 1 ⊞ 2 ≡ 3\na = refl\n";
      accepts ~modules
        "open import Lib renaming (plus to add)\na : 1 ⊞ 2 ≡ 3\na = refl\n";
      rejects ~modules "open import Lib using (other)\na : ℕ\na = 1 ⊞ 2\n"
        "is not a function type";
      rejects ~modules "open import Lib hiding (plus)\na : ℕ\na = 1 ⊞ 2\n"
        "is not a function type");
  it "should ensure that a qualified notation is its module's notation"
    (fun () ->
      (* [M.≈⟨_⟩] names the notation that [M] declares, as in
         [x SR.≈⟨ p ⟩ y] for a reasoning module opened by name. *)
      accepts
        {|
module M where
  step : (x : ℕ) {y : ℕ} → y ≡ y → x ≡ y → x ≡ y
  step x _ p = p
  syntax step x q p = x ≈⟨ p ⟩ q
  infixr 2 step
t : 3 ≡ 3
t = 3 M.≈⟨ refl ⟩ refl
|});
  it "should resolve a qualified operator through its module's fixity"
    (fun () ->
      accepts
        {|
module Arithmetic where
  module Left where
    infixl 6 _⋄_
    _⋄_ : ℕ → ℕ → ℕ
    x ⋄ y = x + x + y

  module Right where
    infixr 6 _⋄_
    _⋄_ : ℕ → ℕ → ℕ
    x ⋄ y = x + x + y

module Alias = Arithmetic

module _ (_⋄_ : ℕ → ℕ → ℕ) where
  left : (1 Alias.Left.⋄ 2 Alias.Left.⋄ 3) ≡ 11
  left = refl
  right : (1 Alias.Right.⋄ 2 Alias.Right.⋄ 3) ≡ 9
  right = refl

record Ops : Set where
  infixl 1 _∘_
  field _∘_ : ℕ → ℕ → ℕ

module _ (o : Ops) where
  module A = Ops o
  equal : (1 A.∘ 2) ≡ A._∘_ 1 2
  equal = refl
|};
      rejects
        {|
module Hidden where
  private
    _⋄_ : ℕ → ℕ → ℕ
    x ⋄ y = x + y
bad : ℕ
bad = 1 Hidden.⋄ 2
|}
        "is not a function type";
      rejects
        {|
module M where
  op : ℕ
  op = 1
  _op_ : (ℕ → ℕ → ℕ) → ℕ → ℕ
  f op n = f n n
bad : ℕ
bad = _+_ M.op 2
|}
        "ambiguous")
