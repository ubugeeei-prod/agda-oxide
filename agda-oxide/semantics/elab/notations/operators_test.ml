let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "operators" @@ fun it ->
  Operator_notations_test.register it;
  Operator_readings_test.register it;
  Html_terms_test.register it;
  it "should ensure that operators of several parts have sections too"
    (fun () ->
      accepts
        {|
if_then_else_ : {A : Set} → ℕ → A → A → A
if zero then x else y = y
if suc n then x else y = x
infix 5 _⟨_⟩_
_⟨_⟩_ : ℕ → (ℕ → ℕ → ℕ) → ℕ → ℕ
x ⟨ f ⟩ y = f x y
a : (if 1 then 2 else_) 3 ≡ 2
a = refl
b : (_⟨ _+_ ⟩ 2) 3 ≡ 5
b = refl
c : (3 ⟨ _+_ ⟩_) 2 ≡ 5
c = refl
|});
  it "should ensure that a hole between two parts may be left open" (fun () ->
      let pairs =
        {|
record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B
⟨_,_⟩ : ℕ → ℕ → ℕ × ℕ
⟨ a , b ⟩ = a , b
|}
      in
      accepts
        (pairs
       ^ {|
a : ⟨ 1 ,_⟩ 2 ≡ (1 , 2)
a = refl
b : ⟨_, 2 ⟩ 1 ≡ (1 , 2)
b = refl
if_then_else_ : Bool → ℕ → ℕ → ℕ
if true then a else b = a
if false then a else b = b
c : (if_then 1 else 2) true ≡ 1
c = refl
d : (if true then_else 2) 5 ≡ 5
d = refl
d₂ : if true then_else_ 5 2 ≡ 5
d₂ = refl
d₃ : if_then 5 else_ false 2 ≡ 2
d₃ = refl
apply : (ℕ → ℕ × ℕ) → ℕ → ℕ × ℕ
apply f n = f n
e : apply ⟨ 3 ,_⟩ 4 ≡ (3 , 4)
e = refl
f : ℕ → ℕ × ℕ
f = ⟨ 7 ,_⟩
|}
        );
      (* It is a function of the operand that is not there. *)
      rejects
        (pairs ^ "bad : ℕ × ℕ\nbad = ⟨ 1 ,_⟩\n")
        "Nat → Nat × Nat !=< Nat × Nat";
      (* A variable of that name is the variable. *)
      accepts (pairs ^ "g : ℕ → ℕ × ℕ\ng ,_⟩ = ⟨ 1 , ,_⟩ ⟩\n"));
  it
    "should ensure that a name that is also an operator part is read by its \
     place" (fun () ->
      (* The operator has a part of its own: the prelude's [_+_] is in scope,
     and a second definition of that name would be refused. *)
      let parity =
        {|
data Sign : Set where
  - ⊹ : Sign
data Parity : Set where
  0ℙ 1ℙ : Parity
infixl 7 _⊹_
_⊹_ : Parity → Parity → Parity
0ℙ ⊹ p = p
1ℙ ⊹ 0ℙ = 1ℙ
1ℙ ⊹ 1ℙ = 0ℙ
f : Sign → Parity
f ⊹ = 0ℙ
f - = 1ℙ
|}
      in
      (* A clause head defines the operator whose signature is waiting; in a
     pattern and alone the name is the constructor. *)
      accepts
        (parity
       ^ {|
a : f ⊹ ≡ 0ℙ
a = refl
b : Sign
b = ⊹
c : Parity → Parity → Parity
c = _⊹_
d : _⊹_ 1ℙ 1ℙ ≡ 0ℙ
d = refl
|}
        );
      (* In an expression that can be read both ways neither reading is taken. *)
      rejects (parity ^ "a : 1ℙ ⊹ 1ℙ ≡ 0ℙ\na = refl\n") "ambiguous";
      rejects (parity ^ "c : Parity\nc = f ⊹ ⊹ f -\n") "ambiguous";
      rejects
        (parity ^ "g : Sign → Sign → Sign\ng s t = s\nd : Sign\nd = g ⊹ -\n")
        "ambiguous");
  it "should ensure that a name with an underscore is still a name" (fun () ->
      (* In a pattern it is a variable, and in scope it is that variable. *)
      accepts "a : ℕ → ℕ\na _+ = _+\nb : (_+ 1) 2 ≡ 3\nb = refl\n";
      accepts "f : (ℕ → ℕ) → ℕ\nf _+ = _+ 1\nb : f suc ≡ 2\nb = refl\n";
      rejects "f : List ℕ → ℕ\nf (_∷ xs) = 0\nf [] = 1\n"
        "only a constructor can be applied");
  it "should ensure that prefix and postfix operators keep to their form"
    (fun () ->
      let operators =
        "infix 6 ⊖_\n\
         ⊖_ : ℕ → ℕ\n\
         ⊖ n = n\n\
         infix 6 _‼\n\
         _‼ : ℕ → ℕ\n\
         n ‼ = n\n\
         infixl 6 _⊕_\n\
         _⊕_ : ℕ → ℕ → ℕ\n\
         m ⊕ n = m + n\n\
         infixr 6 _⊗_\n\
         _⊗_ : ℕ → ℕ → ℕ\n\
         m ⊗ n = m + n\n"
      in
      let parses expression =
        accepts (operators ^ "a : ℕ\na = " ^ expression ^ "\n")
      in
      let fails expression =
        rejects
          (operators ^ "a : ℕ\na = " ^ expression ^ "\n")
          "could not parse this operator application"
      in
      List.iter parses
        [
          "⊖ ⊖ 1";
          "1 ‼ ‼";
          "⊖ 1 ⊗ 2";
          "1 ⊗ ⊖ 2";
          "1 ‼ ⊕ 2";
          "1 ⊕ 2 ‼";
          "⊖ 1 * 2";
          "1 * 2 ‼";
        ];
      List.iter fails
        [
          "⊖ 1 ⊕ 2";
          "1 ⊕ ⊖ 2";
          "1 ‼ ⊗ 2";
          "1 ⊗ 2 ‼";
          "⊖ 1 ‼";
          "1 * ⊖ 2";
          "1 ‼ * 2";
        ]);
  it "should ensure that a shared constructor name has one fixity" (fun () ->
      let own declaration =
        declaration ^ "data V : Set where\n  [] : V\n  _∷_ : ℕ → V → V\n"
      in
      (* A declaration without a fixity takes the one the name already has, in
     expressions and in patterns. *)
      accepts
        (own ""
       ^ {|
l : List ℕ
l = 1 ∷ 2 ∷ []
v : V
v = 1 ∷ 2 ∷ []
f : V → ℕ
f [] = 0
f (x ∷ y ∷ zs) = x
f (x ∷ []) = x
|}
        );
      accepts
        (own "infixr 5 _∷_\n"
       ^ "v : V\nv = 1 ∷ 2 ∷ []\nl : List ℕ\nl = 1 ∷ 2 ∷ []\n");
      (* One level with two associativities is not associative. *)
      accepts (own "infix 5 _∷_\n" ^ "l : List ℕ\nl = 1 ∷ []\n");
      rejects
        (own "infix 5 _∷_\n" ^ "l : List ℕ\nl = 1 ∷ 2 ∷ []\n")
        "could not parse this operator application";
      rejects
        "infixl 5 _∷_\n\
         data V : Set where\n\
        \  [] : V\n\
        \  _∷_ : V → ℕ → V\n\
         v : V\n\
         v = [] ∷ 1 ∷ 2\n"
        "could not parse this operator application";
      (* Two levels are ambiguous even for a single use. *)
      rejects
        (own "infixr 4 _∷_\n" ^ "v : V\nv = 1 ∷ []\n")
        "different precedence levels";
      (* The name itself is still usable. *)
      accepts (own "infixr 4 _∷_\n" ^ "v : V\nv = _∷_ 1 []\n"));
  it "should reject conflicting fixities only for possible spellings" (fun () ->
      let source body =
        {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Nat using (Nat)
module A where
  infix 4 _⊢_⇒_ _⊢_∷_
  _⊢_⇒_ : Nat → Nat → Nat → Nat
  x ⊢ y ⇒ z = x
  _⊢_∷_ : Nat → Nat → Nat → Nat
  x ⊢ y ∷ z = y
module B where
  infix 10 _⊢_⇒_
  _⊢_⇒_ : Nat → Nat → Nat → Nat
  x ⊢ y ⇒ z = z
infix 5 _⊩_⇒_
_⊩_⇒_ : Nat → Nat → Nat → Nat
x ⊩ y ⇒ z = z
|}
        ^ body
      in
      let open_both body = source ("open A\nopen B\n" ^ body) in
      let accepts text = accepts ~bare:true (open_both text) in
      let rejects body = rejects ~bare:true (open_both body) in
      accepts
        {|
left : (1 ⊢ 2 ∷ 3) ≡ 2
left = refl
right : (1 ⊩ 2 ⇒ 3) ≡ 3
right = refl
nested : (1 ⊢ 2 ∷ (1 ⊩ 2 ⇒ 3)) ≡ 2
nested = refl
qualified : (1 A.⊢ 2 ⇒ 3) ≡ 1
qualified = refl
|};
      rejects "wrong : (1 ⊢ 2 ∷ 3) ≡ 3\nwrong = refl\n" "!=<";
      List.iter
        (fun text -> rejects text "different precedence levels")
        [
          "bad : Nat\nbad = 1 ⊢ 2 ⇒ 3\n";
          "bad : Nat → Nat\nbad = 1 ⊢ 2 ⇒_\n";
          "bad : Nat → Nat\nbad = (_⊢ 2 ⇒ 3)\n";
        ]);
  it "should select an infix binding only when one whole parse survives"
    (fun () ->
      let definitions =
        {|
module A where
  infix 4 _⇔_
  _⇔_ : ℕ → ℕ → ℕ
  x ⇔ y = y

module B where
  infix 3 _⇔_
  _⇔_ : ℕ → ℕ → ℕ
  x ⇔ y = x

infix 4 _≈_
_≈_ : ℕ → ℕ → ℕ
x ≈ y = y
|}
      in
      let ordered = definitions ^ "open A\nopen B\n" in
      let reversed = definitions ^ "open B\nopen A\n" in
      let unique =
        {|
left : (0 ≈ 1 ⇔ (2 ≈ 3)) ≡ 1
left = refl
right : (0 ⇔ 1 ≈ 2) ≡ 0
right = refl

infix 3 _⋄_
_⋄_ : ℕ → ℕ → ℕ
x ⋄ y = y
higher : (0 ⋄ 1 ⇔ 2) ≡ 2
higher = refl
|}
      in
      accepts (ordered ^ unique);
      accepts (reversed ^ unique);
      rejects (ordered ^ "bad : ℕ\nbad = 1 ⇔ 2\n") "different precedence levels";
      rejects
        (ordered ^ "bad : ℕ\nbad = (0 ≈ 1) ⇔ (2 ≈ 3)\n")
        "different precedence levels";
      rejects (ordered ^ "wrong : (0 ≈ 1 ⇔ 2) ≡ 2\nwrong = refl\n") "!=<";
      rejects
        (definitions
       ^ "open A\nopen B renaming (_⇔_ to infix 2 _⇔_)\nbad : ℕ\nbad = 1 ⇔ 2\n"
        )
        "different precedence levels");
  it "should ensure that subscripts spell universe levels" (fun () ->
      accepts {|
a : Set₁
a = Set
b : Set₂
b = Set₁
c : Set₁₁
c = Set₁₀
|};
      rejects "a : Set₁\na = Set₁\n" "Set₂ !=< Set₁";
      rejects "a : Setₓ\na = Set\n" "not in scope: Setₓ";
      (* A local name shadows the sort. *)
      accepts "shadow : (Set : Set₁) → Set₁\nshadow Set = Set\n");
  it "should check natural literals up to the arbitrary-precision bound"
    (fun () ->
      accepts "x : ℕ\nx = 4611686018427387903\n";
      accepts "x : ℕ\nx = 99999999999999999999999999\n";
      accepts "x : ℕ\nx = 340282366920938463463374607431768211456\n";
      (* 2^32768 needs one byte more than the bound allows. *)
      rejects
        ("x : ℕ\nx = 0x1" ^ String.make 8192 '0' ^ "\n")
        "outside the supported range")
