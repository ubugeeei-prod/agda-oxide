let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "patterns" @@ fun it ->
  Patterns_arguments_test.register it;
  it "should identify checked absurd lambdas and keep named clauses distinct"
    (fun () ->
      let source left right =
        "data Empty : Set where\nf : Empty → ℕ\nf " ^ left
        ^ "\ng : Empty → ℕ\ng " ^ right ^ "\nsame : f ≡ g\nsame = refl\n"
      in
      accepts
        (source "= λ ()" "= λ ()"
       ^ "applied : (x y : Empty) → f x ≡ g y\n\
          applied x y = refl\n\
          again : (x y : Empty) → f x ≡ f y\n\
          again x y = refl\n");
      rejects (source "()" "()") "!=<";
      rejects (source "= λ ()" "()") "!=<";
      rejects (source "= λ { () }" "= λ { () }") "!=<";
      rejects "bad : ℕ → ℕ\nbad = λ ()\n" "not absurd");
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
  it "should check a dot pattern at an erased constructor argument" (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let source indices second body =
        {|data Indexed : (@0 n : ℕ) → Set where
  wrap : (@0 n : ℕ) → Indexed n

align : ∀ {@0 |}
        ^ indices ^ "} → Indexed n → Indexed " ^ second
        ^ " → ℕ\nalign (wrap n) (wrap .n) = " ^ body ^ "\n"
      in
      accepts ~options (source "n" "n" "0");
      rejects ~options (source "n m" "m" "0") "this dot pattern";
      rejects ~options (source "n" "n" "n") "[VariableIsErased]");
  it "should refine a live index before splitting its erased evidence"
    (fun () ->
      let options = "{-# OPTIONS --erasure #-}\n" in
      let packed =
        {|record Packed (P : ℕ → Set) : Set where
  constructor pack
  field
    value : ℕ
    @0 evidence : P value

|}
      in
      accepts ~options
        (packed
       ^ {|data Witness : List ℕ → ℕ → Set where
  here : ∀ {x xs} → Witness (x ∷ xs) zero
  there : ∀ {x xs n} → Witness xs n → Witness (x ∷ xs) (suc n)

pick : Packed (Witness (0 ∷ [])) → ℕ
pick (pack zero here) = 0
pick (pack (suc n) (there ()))
|}
        );
      rejects ~options
        (packed
       ^ {|pick : Packed (λ _ → Bool) → ℕ
pick (pack zero true) = 0
pick (pack zero false) = 1
pick (pack (suc _) _) = 2
|}
        )
        "[SplitError.ErasedDatatype.SeveralConstructors]");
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
      reject "record T : Set where\n  field _is_ : ℕ → ℕ\nopen T\n");
  it "should preserve projection and constructor patterns ahead of variables"
    (fun () ->
      let projection = {|record R : Set where
  field _⊆_ : ℕ → ℕ
open R
|} in
      accepts
        (projection
       ^ {|select : ℕ → R
select x ⊆ z = x
ok : (select 1 ⊆ 2) ≡ 1
ok = refl
|}
        );
      rejects
        (projection ^ "select : ℕ → ℕ\nselect ⊆ = ⊆\n")
        "could not parse this operator application";
      let constructor = "data T : Set where\n  _⊆_ : ℕ → ℕ → T\n" in
      accepts (constructor ^ "select : T → ℕ\nselect (x ⊆ z) = x\n");
      rejects
        (constructor ^ "select : ℕ → ℕ → ℕ → ℕ\nselect x ⊆ z = ⊆\n")
        "duplicate definition of _⊆_";
      rejects
        {|module M where
  _⊆_ : ℕ → ℕ → ℕ
  m ⊆ n = n
select : ℕ → ℕ → ℕ → ℕ
select x M.⊆ z = x
|}
        "a clause cannot define a qualified name");
  it "should resolve a qualified operator field through nested copatterns"
    (fun () ->
      let prefix = {|record Op : Set where
  field -_ : ℕ → ℕ
|} in
      accepts
        (prefix
       ^ {|record Pair : Set where
  field snd : Op
open Pair
sample : ℕ → Pair
Op.- snd (sample n) = λ _ → n
ok : Op.-_ (snd (sample 1)) 2 ≡ 1
ok = refl
|}
        );
      rejects (prefix ^ "sample : Op\nOp.- sample = 0\n") "Nat !=< Nat → Nat";
      rejects
        (prefix
       ^ {|record Wrong : Set where
  field -_ : ℕ → ℕ
open Wrong
sample : Wrong
Op.- sample = suc
|}
        )
        "is not a field of the record type Wrong";
      rejects
        (prefix
       ^ {|module M where
  -_ : ℕ → ℕ
  - x = x
open Op
sample : Op
M.- sample = suc
|}
        )
        "a clause cannot define a qualified name");
  it "should apply the remaining operands of a qualified infix field" (fun () ->
      accepts
        {|record Op : Set where
  field _⊕_ : ℕ → ℕ
sample : ℕ → Op
sample n Op.⊕ m = n
ok : Op._⊕_ (sample 1) 2 ≡ 1
ok = refl
|});
  it "should check types, coverage, and recursive calls in literal splits"
    (fun () ->
      let prefix = "open import Agda.Builtin.String using (String)\n" in
      rejects
        (prefix ^ "f : String → ℕ\nf \"\" = 0\n")
        "incomplete pattern matching";
      rejects
        (prefix ^ "f : ℕ → ℕ\nf \"\" = 0\nf _ = 1\n")
        "a literal pattern cannot match";
      rejects
        (prefix
       ^ "data Choice : Set where a b : Choice\n\
          f : Choice → ℕ\n\
          f a = 0\n\
          f \"\" = 1\n")
        "a literal pattern cannot match";
      rejects
        (prefix ^ "f : String → ℕ\nf \"\" = 0\nf s = f s\n")
        "termination checking failed");
  let vec =
    {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷ᵛ_ : ∀ {n} → A → Vec A n → Vec A (suc n)
|}
  in
  it "should ensure that hidden fields get wildcards or names" (fun () ->
      accepts
        (vec
       ^ {|
head : ∀ {A n} → Vec A (suc n) → A
head (x ∷ᵛ xs) = x
length : ∀ {A n} → Vec A n → ℕ
length [] = 0
length (_∷ᵛ_ {n} x xs) = suc n
length′ : ∀ {A n} → Vec A n → ℕ
length′ [] = 0
length′ (_∷ᵛ_ {n = k} x xs) = suc k
|}
        );
      rejects
        (vec
       ^ "f : ∀ {A n} → Vec A n → ℕ\nf (_∷ᵛ_ {m = k} x xs) = k\nf [] = 0\n")
        "unexpected hidden pattern");
  it "should ensure that constructor patterns take exactly their fields"
    (fun () ->
      rejects "f : ℕ → ℕ\nf (suc n m) = n\nf zero = 0\n" "too many arguments";
      rejects "f : ℕ → ℕ\nf (suc) = 0\nf zero = 0\n" "too few arguments";
      rejects "f : ℕ → ℕ\nf (n m) = n\n" "only a constructor can be applied";
      (* A name that is not a constructor is a variable. *)
      accepts "f : ℕ → ℕ\nf anything = anything\n");
  (* Agda's parser flattens an application in a parenthesised head. Pinned
     Agda 2.8.0 accepts the first three and rejects the others. *)
  it "should apply a constructor written in parentheses" (fun () ->
      accepts "f : ℕ → ℕ\nf zero = 0\nf ((suc) x) = x\n";
      accepts "f : ℕ → ℕ\nf zero = 0\nf (((suc)) x) = x\n";
      accepts "f : List ℕ → ℕ\nf [] = 0\nf ((_∷_ x) xs) = x\n";
      rejects "f : ℕ → ℕ → ℕ\nf zero y = 0\nf ((suc x) y) = x\n"
        "too many arguments";
      rejects "f : List ℕ → ℕ\nf [] = 0\nf ((x ∷ xs) y) = x\n"
        "too many arguments in a constructor pattern";
      rejects "f : ℕ → ℕ\nf ((n) m) = n\n" "only a constructor can be applied");
  it "should align trailing fields after parenthesized infix patterns"
    (fun () ->
      let source tail =
        "data Four : Set where\n  _·_ : ℕ → ℕ → {pivot : ℕ} → ℕ → Four\n"
        ^ "pick : Four → ℕ\npick ((x · y) {pivot = z}" ^ tail ^ ") = z\n"
      in
      accepts (source " t" ^ "check : pick ((0 · 1) {2} 3) ≡ 2\ncheck = refl\n");
      rejects (source "") "too few arguments in a constructor pattern";
      rejects (source " t u") "too many arguments in a constructor pattern");
  it "should resolve qualified constructors in patterns and using bindings"
    (fun () ->
      accepts
        {|
module Hidden where
  data Triple : Set where
    _◁_▷_ : ℕ → ℕ → ℕ → Triple

  record Pair : Set where
    constructor _,_
    field first second : ℕ

first : Hidden.Triple → ℕ
first (x Hidden.◁ y ▷ z) = x

first-law : first (2 Hidden.◁ 3 ▷ 4) ≡ 2
first-law = refl

second : Hidden.Pair → ℕ
second p using x Hidden., y ← p = y

second-law : second (2 Hidden., 3) ≡ 3
second-law = refl

second-prefix : Hidden.Pair → ℕ
second-prefix p using Hidden._,_ x y ← p = y

second-prefix-law : second-prefix (2 Hidden., 3) ≡ 3
second-prefix-law = refl
|});
  it "should ensure that hidden arguments of a function can be matched"
    (fun () ->
      accepts
        {|
f : {n : ℕ} → ℕ
f {zero} = 0
f {suc n} = n
a : f {3} ≡ 2
a = refl
g : {m n : ℕ} → ℕ
g {n = k} = k
b : g {1} {2} ≡ 2
b = refl
|};
      rejects "f : ℕ → ℕ\nf {n} = n\n" "unexpected hidden argument pattern");
  it "should ensure that literals, as-patterns, and wildcards are patterns"
    (fun () ->
      accepts
        {|
f : ℕ → ℕ
f 0 = 10
f 1 = 11
f (suc (suc n)) = n
a : f 0 + f 1 + f 5 ≡ 24
a = refl
dup : List ℕ → List ℕ
dup [] = []
dup whole@(x ∷ _) = x ∷ whole
b : dup (1 ∷ 2 ∷ []) ≡ 1 ∷ 1 ∷ 2 ∷ []
b = refl
|};
      rejects "f : ℕ → ℕ → ℕ\nf n n = n\n" "repeated pattern variable");
  it "should check dotted hidden indices after matching the constructor"
    (fun () ->
      let tag = {|data Tag : ℕ → Set where
  tag : (x : ℕ) → Tag (suc x)
|} in
      let hidden pattern =
        tag ^ "f : {n : ℕ} → Tag n → ℕ\nf ." ^ pattern
        ^ " (tag x) = x\nok : f (tag 4) ≡ 4\nok = refl\n"
      in
      accepts (hidden "{n = suc x}");
      accepts (hidden "{suc x}");
      rejects (hidden "{n = zero}") "forced to be suc x";
      rejects (hidden "{other = suc x}") "unexpected hidden argument pattern";
      rejects (hidden "{n = unknown}") "not in scope: unknown";
      accepts
        (tag
       ^ {|f : {{n : ℕ}} → Tag n → ℕ
f .{{n = suc x}} (tag x) = x
ok : f {{5}} (tag 4) ≡ 4
ok = refl
|}
        ));
  it "should name a hidden argument that a pattern matches" (fun () ->
      accepts
        {|
pred : {n : ℕ} → ℕ
pred n@{suc m} = n + m
pred {zero} = 0

values : pred {3} ≡ 5
values = refl
|});
  it "should refuse reflection beyond name literals until it is checked"
    (fun () ->
      rejects "x : ℕ\nx = unquote zero\n" "a tactic needs the";
      rejects "f : ℕ → ℕ\nf (quote zero) = 0\nf _ = 1\n"
        "quote needs the QNAME builtin";
      rejects "unquoteDecl f = m\n" "unquote needs the QNAME builtin";
      rejects "macro\n  m : ℕ\n  m = 0\n" "a tactic needs the AGDATERM builtin";
      rejects "x : ℕ\nx = 0.5\n"
        "a floating-point literal needs the FLOAT builtin");
  it "should refuse unfolding outside opaque blocks" (fun () ->
      rejects "x : ℕ\nx = 0\nunfolding x\n"
        "Unfolding declarations can only appear as the first declaration");
  it "should refuse face constraints in patterns and expressions" (fun () ->
      rejects "f : ℕ → ℕ\nf (n = 0) = 0\n"
        "unsupported: cubical face constraints";
      rejects "f : ℕ → ℕ\nf = λ { (n = 0) → 0 }\n"
        "unsupported: cubical face constraints";
      rejects "x : ℕ\nx = (0 = 0)\n" "unsupported: cubical face constraints");
  it "should ensure that clause heads must name the function" (fun () ->
      rejects "f : ℕ → ℕ\nf n = n\ng n = n\n" "missing type signature for g";
      rejects "f : ℕ → ℕ\n... | zero = 0\n" "ellipsis";
      rejects
        "x : ℕ\nx = 0\ndata D : Set where\n  c : D\nf : D → ℕ\nf M.c = 0\n"
        "must be a constructor");
  it "should reject unusable numeric and textual literal patterns" (fun () ->
      rejects "f : ℕ → ℕ\nf -1 = 0\nf _ = 1\n"
        "negative literals cannot be used in patterns";
      accepts "f : ℕ → ℕ\nf -0 = 0\nf _ = 1\na : f 0 ≡ 0\na = refl\n";
      accepts "f : ℕ → ℕ\nf 256 = 0\nf _ = 1\na : f 256 ≡ 0\na = refl\n";
      rejects "f : ℕ → ℕ\nf 257 = 0\nf _ = 1\n"
        "unsupported: this literal pattern";
      rejects ~bare:true
        "module test where\ndata T : Set where\n  t : T\nf : T → T\nf 0 = t\n"
        "unsupported: this literal pattern";
      let chars = "open import Agda.Builtin.Char\n" in
      rejects
        (chars ^ "f : Char → ℕ\nf '\\55296' = 0\nf _ = 1\n")
        "a character literal cannot be a surrogate";
      rejects
        "open import Agda.Builtin.String\n\
         f : String → ℕ\n\
         f \"\\q\" = 0\n\
         f _ = 1\n"
        "escape");
  it "should refuse a pattern name that is a constructor and a synonym"
    (fun () ->
      (* Agda 2.8.0: "Ambiguous name c". Two constructors are resolved by
         the type instead. *)
      let opened second =
        "module A where\n  data D : Set where\n    c : D\nmodule B where\n"
        ^ second ^ "open A\nopen B\nf : A.D → ℕ\nf c = 0\n"
      in
      rejects (opened "  pattern c = 0\n") "ambiguous name";
      accepts (opened "  data E : Set where\n    c : E\n"));
  it "should reject expressions that are not patterns" (fun () ->
      rejects "f : (ℕ → ℕ) → ℕ\nf (λ x → x) = 0\n" "this is not a pattern";
      rejects
        "record P : Set where\n\
        \  field\n\
        \    x : ℕ\n\
         f : P → ℕ\n\
         f record { x = a ; x = b } = a\n"
        "duplicate record field: x";
      rejects "f : ℕ → ℕ\nf record { absent = a } = a\n"
        "no record in scope has the written fields");
  it "should reject clause shapes that define nothing they can check" (fun () ->
      rejects "f : ℕ → ℕ\nf n with n\n... x | zero = 0\n... x | suc m = m\n"
        "an ellipsis cannot take further patterns";
      rejects "f : ℕ\n... | x = 0\n" "an ellipsis needs a preceding with clause";
      rejects "module M where\n  f : ℕ\n  f = 0\nM.f = 1\n"
        "expected a function clause");
  it "should refuse a named where module below a with clause" (fun () ->
      (* Pinned Agda accepts this; it is refused as unsupported. *)
      rejects
        {|
f : ℕ → ℕ
f n with n
... | k = h
  module W where
    h : ℕ
    h = 0
|}
        "unsupported: a named where module in a with")

let () = Patterns_lambda_differential_test.run ()
