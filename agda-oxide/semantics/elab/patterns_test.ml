let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "patterns" @@ fun it ->
  it "should use the constructor reading of an operator-shaped pattern"
    (fun () ->
      let source =
        {|
{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Equality using (_≡_; refl)
[_,_] : Nat → Nat → Nat
[ x , y ] = x
ordinary : [ 3 , 8 ] ≡ 3
ordinary = refl
record First (A : Set) : Set where
  constructor [_]
  field .extract : A
record Second (A : Set) : Set where
  constructor [_]
  field .extract : A
|}
      in
      accepts ~bare:true
        (source
       ^ {|
drop : First (Σ Nat (λ _ → Nat)) → First Nat
drop [ x , y ] .First.extract = y
|}
        );
      rejects ~bare:true
        (source
       ^ "unknown : _ → First Nat\nunknown [ x , y ] .First.extract = y\n")
        "not a defined datatype";
      rejects ~bare:true
        (source ^ "wrong : Nat → Nat\nwrong [ x , y ] = y\nwrong _ = 0\n")
        "this clause is unreachable and was not checked");
  it "should bind fields of a constructor forced by a later pattern" (fun () ->
      let program clauses =
        "data Box : ℕ → Set where\n\
        \  pack : (x : ℕ) → Box (suc x)\n\
         f : (n : ℕ) → Box n → ℕ\n" ^ clauses
      in
      accepts
        (program "f (.suc k) (pack _) = k\nok : f 3 (pack 2) ≡ 2\nok = refl\n");
      accepts (program "f _ (pack zero) = 0\nf (.suc k) (pack _) = k\n");
      accepts
        (program "f (.suc zero) (pack _) = 0\nf (.suc (suc k)) (pack _) = k\n");
      rejects
        (program "f _ (pack zero) = 0\nf (.suc k) _ = k\n")
        "dotted constructor is not forced";
      rejects (program "f (.(suc k)) (pack _) = k\n") "not in scope";
      rejects (program "f (.suc k l) (pack _) = k\n") "too many arguments";
      rejects
        (program "f (.suc k) (pack _) = k\nbad : f 3 (pack 2) ≡ 3\nbad = refl\n")
        "!=<");
  it "should require a forced head unless record eta determines it" (fun () ->
      accepts
        "record R : Set where\n\
        \  constructor put\n\
        \  field value : ℕ\n\
         f : R → ℕ\n\
         f (.put k) = k\n";
      accepts
        "data Witness (n : ℕ) : Set where\n\
        \  pair : (x : ℕ) → n ≡ suc x → Witness n\n\
         f : {n : ℕ} → Witness n → ℕ\n\
         f {.suc x} (pair x refl) = x\n\
         ok : f (pair 2 refl) ≡ 2\n\
         ok = refl\n";
      rejects "f : ℕ → ℕ\nf zero = zero\nf (.suc k) = k\n"
        "dotted constructor is not forced";
      rejects "f : ℕ → ℕ\nf (.suc k) = k\nf zero = zero\n"
        "dotted constructor is not forced";
      rejects "copy : ℕ → ℕ\ncopy x = x\nf : ℕ → ℕ\nf (.copy x) = x\n"
        "expected a constructor");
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

(* Generated pattern lambdas and absurd lambdas in argument positions,
   compared with pinned Agda 2.8.0. *)
let () =
  describe "pattern lambda differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     missing clause, an absurd pattern at an inhabited type, a right side or
     an arity that does not match, or a call that does not decrease. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let t body = add (Printf.sprintf "t%d : ℕ\nt%d = %s\n" d d body) in
      match pick state 18 with
      | 0 ->
          t
            (Printf.sprintf "app (λ { %s(suc n) → n }) %d"
               (pick2 "zero → 1 ; " "") (pick state 3))
      | 1 -> t (Printf.sprintf "%s (λ ())" (pick2 "useEmpty" "useNat"))
      | 2 -> t (Printf.sprintf "useFin %s (λ ())" (pick2 "{zero}" "{suc zero}"))
      | 3 ->
          t
            (Printf.sprintf "useNotIn {%s} {1 ∷ []} (λ { (there ()) })"
               (pick2 "0" "1"))
      | 4 ->
          t
            (Printf.sprintf "app (λ { (a , b) → %s }) (1 , 2)"
               (pick2 "a + b" "a , b"))
      | 5 ->
          t
            (Printf.sprintf "app2 (λ { zero y → y ; (suc x) %s→ x }) %d 3"
               (pick2 "y " "") (pick state 3))
      | 6 ->
          t
            (Printf.sprintf "useVec (λ { %s(cons x _) → x })"
               (pick2 "nil → 0 ; " ""))
      | 7 ->
          t (Printf.sprintf "%s (λ { refl → refl })" (pick2 "useSym" "useSuc"))
      | 8 -> t (Printf.sprintf "%s (λ ())" (pick2 "useOneZero" "useOneOne"))
      | 9 ->
          t
            (Printf.sprintf
               "app (λ { zero → app (λ { %s(suc m) → m }) 1 ; (suc n) → n }) %d"
               (pick2 "zero → 0 ; " "") (pick state 2))
      | 10 ->
          add
            (Printf.sprintf
               "r%d : ℕ → ℕ\n\
                r%d zero = 0\n\
                r%d (suc n) = app (λ { zero → r%d n ; (suc m) → r%d %s }) n\n"
               d d d d d (pick2 "n" "(suc n)"))
      | 11 ->
          t
            (Printf.sprintf "app (λ { true → 1 %s}) %s"
               (pick2 "; false → 0 " "")
               (if pick state 2 = 0 then "true" else "false"))
      | 12 ->
          add
            (Printf.sprintf
               "d%d : (n : ℕ) → Vec ℕ n → ℕ\n\
                d%d = λ { zero nil → 0 ; (suc n) %s }\n"
               d d
               (pick2 "(cons x xs) → x" "nil → n"))
      | 13 ->
          t
            (Printf.sprintf "app {Fin %s} (λ { fz → 0 ; (fs ()) }) fz"
               (pick2 "1" "2"))
      | 14 ->
          t
            (Printf.sprintf "app (λ where\n  zero → 0\n  %s) 2"
               (pick2 "(suc n) → n" "(suc zero) → 1"))
      | 15 ->
          t (Printf.sprintf "first (λ { .fst → 1 %s})" (pick2 "; .snd → 2 " ""))
      | 16 ->
          t
            (Printf.sprintf "%s (λ { {()} })"
               (pick2 "useHiddenEmpty" "useHiddenNat"))
      | _ ->
          t
            (Printf.sprintf "useApart (%s ∷ ((λ ()) ∷ nil))"
               (pick2 "(λ { (there ()) })" "(λ ())"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data Fin : ℕ → Set where\n\
      \  fz : {n : ℕ} → Fin (suc n)\n\
      \  fs : {n : ℕ} → Fin n → Fin (suc n)\n\
       data Vec (A : Set) : ℕ → Set where\n\
      \  nil : Vec A zero\n\
      \  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
       data _∈_ (a : ℕ) : List ℕ → Set where\n\
      \  here : {as : List ℕ} → a ∈ (a ∷ as)\n\
      \  there : {b : ℕ} {as : List ℕ} → a ∈ as → a ∈ (b ∷ as)\n\
       data Apart : List ℕ → Set where\n\
      \  nil : Apart []\n\
      \  _∷_ : {a : ℕ} {as : List ℕ} → (a ∈ as → ⊥) → Apart as → Apart (a ∷ as)\n\
       record _×_ (A B : Set) : Set where\n\
      \  constructor _,_\n\
      \  field\n\
      \    fst : A\n\
      \    snd : B\n\
       open _×_\n\
       app : {A B : Set} → (A → B) → A → B\n\
       app f x = f x\n\
       app2 : {A B C : Set} → (A → B → C) → A → B → C\n\
       app2 f x y = f x y\n\
       useEmpty : (⊥ → ℕ) → ℕ\n\
       useEmpty _ = 0\n\
       useNat : (ℕ → ℕ) → ℕ\n\
       useNat f = f 0\n\
       useFin : {n : ℕ} → (Fin n → ℕ) → ℕ\n\
       useFin _ = 0\n\
       useNotIn : {a : ℕ} {as : List ℕ} → (a ∈ as → ⊥) → ℕ\n\
       useNotIn _ = 0\n\
       useVec : ({n : ℕ} → Vec ℕ n → ℕ) → ℕ\n\
       useVec f = f (cons 1 nil)\n\
       useSym : ({x y : ℕ} → x ≡ y → y ≡ x) → ℕ\n\
       useSym _ = 0\n\
       useSuc : ({x y : ℕ} → x ≡ y → suc x ≡ y) → ℕ\n\
       useSuc _ = 0\n\
       useOneZero : (1 ≡ 0 → ⊥) → ℕ\n\
       useOneZero _ = 0\n\
       useOneOne : (1 ≡ 1 → ⊥) → ℕ\n\
       useOneOne _ = 0\n\
       first : ℕ × ℕ → ℕ\n\
       first p = fst p\n\
       useHiddenEmpty : ({_ : ⊥} → ℕ) → ℕ\n\
       useHiddenEmpty _ = 0\n\
       useHiddenNat : ({_ : ℕ} → ℕ) → ℕ\n\
       useHiddenNat _ = 0\n\
       useApart : Apart (0 ∷ 1 ∷ []) → ℕ\n\
       useApart _ = 0\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "L%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
     [A]ccepted or [R]ejected. *)
  let agda =
    "RRARRRRAARAAARAAAARARRARRARAAAARRARARRAAAAAAAARAAAARRRAARAAAARAAARAARRAAAAAAARARARAARAAAARRAAARARARARAARAARRRAARAAARRAAAAAAARRAARAARAAARARAARRARRARRAAARAAAAARAAAARRAARARAAARRRAAARARARAAARAARARRRAAARRRRRAARAAAARARRRARRARAAAARARAAAAAARRAAAARRARRAAARRAAAARARRAARRAARARARAAARAARARAAAARARAAARAARRAARAAAARRRAAARRRARRARARAARAARAAAAAAAARAARARAAAAARRAAAAAARAAARAARARAARAARRAAAARRRARRARRRAARAAAARRRRRARARRARAARRRRRARAARRRARAAAAARRRAAARARRARARRRRAAARAARAAARRAARAARAARARARRRAARAARARARAARRRARARARRRAARARRARAAARAAARRAARRARAAARAARARARRARARRAAAAAAAARAAAARRARRARRARARARRARRARAARAAAARRRRAARARARRRARARRAAAARRRARRRRRRRAAARRRAARRAAARAAAARRAARAARRAAAAAARRARRARAARAARAARAARRRAAARARRRAAAAAAAAAAARRAARRAAARAARAAAAAAAAAARRARARARRRAARRRRARARARARAAARRRAAAAAARRAAAARRARRAAAAAARARRRAARARRARARRRRARAARRRRAARAARARRRARAAARRARAARRRRARARAAARRAAAARRARRAAARARRRARRRAARARAAARARAAARARRAAAARAARARRAARRRRAARRRAARAAAAAAARARAAARARAAARAAARARRARRRRARAARAAARAAARARRAAARARARARAAARRAARARAAAAARARRRRARARARARARARAARRARRRAAARRRRAAARARRARRARRARARAAAARRRRAARRAARRRAAAARAARAAARRAAARRAAAARARARAARRRRAAAAAARRAARAARAAAARARAAAAAAARRRARARARRAARAARAAAARAAAAARAAARRRAAAAARAARARRAAAAAAAAARRRRARRARRRARRAAARRARARRRRARRRRARAAARAAARAAAAAAAAARRAARAAARRRARAARAARRARAAAAAAARAAAAAAAAARAARRAAAARAAARAARRRRRARAAAAAARRAAAARRARARRAAAAARRRARRRAARAAARAARAAAARRAAARAARAAARAARAAAAARRARARAARAAAARRRARRAAARRRRARARAAAAARRAARRARAARRAAAAAARRARAAAARAAAAARAAARAAARRARRAAAAARAAARARAARAARARAAARARRARAAAARRRARRAARRRRRRAAAAARAARRARARARRRAARRARARRRRRRAAAAAAAAAAAAARAARARRAAARARARRRAAARARARARARRRAAARARARRRRAARAAAARARARRRRRRRRRRAAAARARRAARRARRAARAARRAARRRRAARARARAARRARAAAAAAARAAAARRRRAAAARAAAARAAAAAARRAARRARARAAAARRAAAARRARRAARRAARRAAAAARRRRRAAARARRAARRAAARARARARRAARRARAARRARAAAARAAAARRRAAARARRAAARAAAAAARRAAARRRRRRAARAARARARRRAARRAARARARAAARAAARAARRRRRARRARAAARAAAAARAAAARARRAAAARRAAARARARRAARARARAAAAARAAAAAAAARRARAARARAARAARARAAAAAARRAAAARRAARARAAARRRRRARAAAARARAARARAAAAARRARRRRARRARRARARAAARRRRRAARAAARRAAAARAARARAAARAAAAARAAARRAAARAAAAARRAARRARAAARARAAAARRRAARARARAARRRARRRAARAARRARRAAARAAARRARARARAAAARRRAARAAARRRAAARARAAAAARAAAARARAAARAAARRARAAARRARARRAAAAAAAAAAAARAARRRARRRRAARAARRAAAAARRARRARRRRAAAAAARAARAAAAARRRARAARRRAARAARRRAARARAAAAARAARAAAAAARAARRARAAAARAAAARAAAAAARRARARRRAAARRAAARRRARRAARRAARAARARARAARARRAAAAAAARARRAAARRRRRAAAARAARRAAAARAAAAARAARRARRAAARAARAAAAAAAAARARRAARARAAAAAARRRRRRRRRARRAARARRARRRRAARRAAARAARARRARAARARARARARARAARAAAAARARRARARRRRRRAAARAAAARAAARRAAARARRAARAARARAARRRRARARARARAAAARRAAAARARRAARARAAARARAARRAARAARAAAAAARARRRRARRRAARAARAAAARRARRARRARARAARRARARAARRAAARAAAAAAAARAARAARAAAARRAAARARARARAARAARAARAAARAAARRARRAARAAAARRAAAAAAARRAARRRAAARRRAAARARRAAAARARARARARRAAARAAAARRAARAARRRAARRARARRAARAAAARARARRAARRRAARAARAARRARRRRRAARRAAARRRAAARRARRAAAAARAARRRRARRRRRRRARRRAAAARAARARARRRAARARRRAARAARRRARARARAARRRRAAAAAARRAAARARRARRAARARAAARRRRAAARARRAAAARAAAAAARRAAAARRRARARRAARARAAAARAARRAARAARARRARRRRARRRARRARARARRRARRARARRRAAARAAAAAAAAARAAARRARAARAAARRRAAARRAARAAARAAARRAARAARARRAAAAARRARAARARRARARRAAAARAAARRARAAARRARAAARAARRARARAARAAAAAAAAAARR"
  in
  match Sys.getenv_opt "AGX_PATTERN_LAMBDA_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_PATTERN_LAMBDA_SEED") in
          let count = int_of_string (Sys.getenv "AGX_PATTERN_LAMBDA_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      it "should decide generated pattern lambdas as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"d4fdc4be0d2e101223bab640fc8ee546"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "L%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
