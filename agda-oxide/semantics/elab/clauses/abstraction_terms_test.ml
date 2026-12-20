let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should expose recursive calls under the last binder of a rewrite goal"
    (fun () ->
      let source goal index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

f : Nat → Nat → Nat
f zero x = x
f (suc n) x = suc (f n x)
postulate law : ∀ n → f n ≡ (λ x → x)

test : ∀ n (m : Nat) → %s
test n m rewrite law %s = refl
|}
          goal index
      in
      accepts ~bare:true (source "f (suc n) ≡ suc" "n");
      accepts ~bare:true (source "suc ≡ f (suc n)" "n");
      rejects ~bare:true (source "f (suc n) ≡ suc" "m") "!=<");
  it "should check a blocked split and still refine a matching goal" (fun () ->
      let source tree goal branch =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Bool → Tree
  node : Tree → Tree → Tree
grow : Nat → Bool → Tree
grow zero b = leaf b
grow (suc n) b = node (grow n b) (grow n b)
choose : (Bool → Tree) → Bool → Bool
choose _ true = true
choose _ false = false
data Result : Bool → Set where
  yes : Result true
  no : Result false
test : (b : Bool) → Result %s
test b with choose (λ c → %s c) b
... | true = yes
... | false = %s
|}
          goal tree branch
      in
      let check body = Check.run ~max_steps:2_000 (Source.of_string body) in
      Result.iter_error
        (fun e -> Test.failf "%s" e.Check.message)
        (check (source "grow 14" "true" "yes"));
      let error = Result.get_error (check (source "grow 14" "true" "no")) in
      Test.assert_eq ~expected:Check.Typing error.kind;
      Test.assert_eq ~expected:"Result false !=< Result true" error.message;
      let dependent = source "leaf" "(choose (λ c → leaf c) b)" in
      accepts ~bare:true (dependent "no");
      rejects ~bare:true (dependent "yes") "Result true !=< Result false");
  it "should refine enclosing arguments used by separate with branches"
    (fun () ->
      let source left right =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
postulate
  choose : Nat → Bool
  P : Bool → Set
  consume : (b : Bool) → P b → Nat
  keep : (b : Bool) → P b → P b

f : (n : Nat) → P (choose n) → P (choose n) → Nat
f n p q = local zero
  where
  local : Nat → Nat
  local _ with choose n
  ... | true = consume %s p
  ... | false = consume false (keep %s q)
|}
          left right
      in
      accepts ~bare:true (source "true" "false");
      rejects ~bare:true (source "false" "false") "!=<";
      rejects ~bare:true (source "true" "true") "!=<");
  it "should distinguish a record call from its fields in a projected index"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_)
postulate
  P : Nat → Set
  g : Nat → Nat
  p : ∀ n → P n
  law : ∀ n → g n ≡ zero
record Pack (n : Nat) : Set where
  field proof : P (g n)
make : ∀ n → Pack n
make n = record { proof = p (g n) }
record Carrier : Set₁ where
  field
    D : Set
    a : D
postulate H : {D : Set} → D → Set
postulate X : ∀ n → Pack n → Carrier
call : Nat → Carrier
call n = X n (%s)
data Box (A : Set) : Set where
  box : A → Box A
postulate fetch : ∀ n → let open Carrier (call n) in Box (H a)
test : Nat → Nat
test n with fetch n
... | box x rewrite law n = zero
|}
          argument
      in
      accepts ~bare:true (source "make n");
      rejects ~bare:true
        (source "record { proof = p (g n) }")
        "the type of the generated with-function is not well-formed");
  it "should rewrite evidence passed from a record field lambda" (fun () ->
      let source body =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record R : Set where
  field run : Nat → Nat
postulate
  P Q : Nat → Set
  law : P ≡ Q
  use : Nat → Q zero → Nat
test : P zero → R
test p = helper
  where
    helper : R
    helper rewrite law = record { run = |}
        ^ body ^ " }\n"
      in
      accepts ~bare:true (source "λ x → use x p");
      rejects ~bare:true (source "λ p → use p p") "Nat !=< Q 0");
  it "should reindex a partially refined record used by a nested rewrite"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
postulate
  f : Nat → Nat
  P : Nat → Set
  use : ∀ k → P (f k) → Nat
  law : ∀ n → f n ≡ n
record R : Set where
  field
    idx : Nat
    val : P idx
data W (m : Nat) : Set where
  w : ∀ n (k : Nat) → m ≡ f n → P (f k) → W m
postulate wit : ∀ m → W m
test : R → Nat
test r = helper
  where
    open R r using (idx; val)
    helper : Nat
    helper with wit idx
    ... | w n k refl q rewrite law k = use |}
        ^ index ^ " val\n"
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "k") "P (f n) !=< P (f k)");
  it "should keep a refined outer index when a rewrite moves the other index"
    (fun () ->
      let source index =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
postulate
  f : Nat → Nat
  P : Nat → Set
  use : ∀ k → P (f k) → Nat
  law : ∀ n → f n ≡ n
record R (m : Nat) : Set where
  field
    val : P m
data W (m : Nat) : Set where
  w : ∀ n (k : Nat) → m ≡ f n → P (f k) → W m
postulate wit : ∀ m → W m
test : ∀ m → R m → Nat
test m r = helper
  where
    open R r using (val)
    helper : Nat
    helper with wit m
    ... | w n k refl q rewrite law k = use |}
        ^ index ^ " val\n"
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "k") "P (f n) !=< P (f k)");
  it "should transport both the next equation argument and the result"
    (fun () ->
      accepts ~bare:true
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
postulate
  f : Nat → Nat
  P : Nat → Set
  Q : Nat → Nat → Set
  law : ∀ n → f n ≡ zero
  use : P zero → ∀ a → a ≡ zero
test : ∀ n a → P (f n) → Q (f n) a → Q zero zero
test n a p q = helper
  where
    helper : Q zero zero
    helper rewrite law n | use p a = q
|});
  it "should transport a returned proof through each enclosing rewrite"
    (fun () ->
      let source middle =
        {|
open import Agda.Builtin.Nat using (Nat; suc; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
postulate
  f : Nat → Nat
  P : Nat → Nat → Nat → Set
test : ∀ a b c x y z → f a ≡ x → f b ≡ |}
        ^ middle
        ^ {| → f c ≡ z →
       P (f a) (f b) (f c) → P x y z
test a b c x y z p q r v = helper
  where
    helper : P x y z
    helper rewrite p
           rewrite q
           rewrite r = v
|}
      in
      accepts ~bare:true (source "y");
      rejects ~bare:true (source "x") "!=< P x y z");
  it "should transport a rewritten record captured by a nested with-function"
    (fun () ->
      let source extra rewrite family =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
record Box (P : Nat → Set) : Set where
  field
    index : Nat
    proof : P index
data View : Nat → Set where
  view : ∀ n → View n
postulate K : Nat → Nat → Set
record Pack (n : Nat) : Set where
  field wrapped : Box (K n)
module M (k : Nat) (B : Nat → Set) (eq : K k ≡ B)%s where
  test : Pack k → Nat
  test box with box
  ... | record { wrapped = record { index = n ; proof = p } } rewrite eq%s = outer zero
    where
      checked : %s n
      checked = p
      f : Nat → Nat
      f m with m
      ... | zero = n
      ... | suc k = k
      outer : ∀ i → Nat
      outer i with view (f i)
      ... | view j = j
|}
          extra rewrite family
      in
      let single = source "" "" in
      accepts ~bare:true (single "B");
      rejects ~bare:true (single "K k") "B n !=< K k n";
      let split = source "" " with view n\n  ... | view j" in
      accepts ~bare:true (split "B");
      rejects ~bare:true (split "K k") "!=< K k";
      let chain = source " (C : Nat → Set) (eq′ : B ≡ C)" " | eq′" in
      accepts ~bare:true (chain "C");
      rejects ~bare:true (chain "K k") "C n !=< K k n");
  it "should keep dependent constructor fields across an intervening split"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
postulate P : Nat → Set
data Box : Set where
  box : ∀ n → P n → Box
record Pack : Set where
  field wrapped : Box
data View : Nat → Set where
  view : ∀ n → View n
postulate law : ∀ n → n ≡ zero
test : Pack → Nat
test b with b
... | record { wrapped = box n p } rewrite law n with view zero
... | view j = outer j
  where
    checked : P %s
    checked = p
    f : Nat → Nat
    f m with m
    ... | zero = j
    ... | suc k = k
    outer : ∀ i → Nat
    outer i with view (f i)
    ... | view k = k
|}
          index
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "n") "!=< P n");
  it "should retain the rewritten proof in a nested with clause unless shadowed"
    (fun () ->
      let source pattern =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)

postulate
  f : Nat → Nat
  P : Nat → Set
  law : ∀ n → f n ≡ zero
  tag : P zero → Nat
  use : P zero → ∀ a → a ≡ zero

test : ∀ n a → P (f n) → a ≡ zero
test n a p = helper
  where
    helper : a ≡ zero
    helper rewrite law n with tag p
    ... | %s rewrite use p a = refl
|}
          pattern
      in
      accepts ~bare:true (source "_");
      rejects ~bare:true (source "p") "Nat !=< P 0");
  it "should transport both indices before a later rewrite uses the proof"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

postulate
  f : Nat → Nat
  P : Nat → Nat → Set
  law : ∀ n → f n ≡ zero
  use : P zero zero → ∀ a → a ≡ zero

test : ∀ n m a → P (f %s) (f m) → a ≡ zero
test n m a p = helper
  where
    helper : a ≡ zero
    helper rewrite law n | law m | use p a = refl
|}
          index
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "(suc n)") "!=< P 0 0");
  it "should rewrite through a function argument expanded inside a lambda"
    (fun () ->
      let source application =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
Op = Nat → Nat → Nat
F = Nat → Op → Nat
postulate
  f g : F
  act : F → Nat
  law : (λ n → f (suc n)) ≡ g

test : act (λ n h → f (suc n) (λ x y → %s)) ≡ act g
test rewrite law = refl
|}
          application
      in
      accepts ~bare:true (source "h x y");
      rejects ~bare:true (source "h y x") "!=<";
      rejects ~bare:true (source "h x x") "!=<";
      rejects ~bare:true (source "h n y") "!=<");
  it "should transport enclosing evidence through an inversion before rewriting"
    (fun () ->
      let source index name =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_)
postulate
  act : Nat → Nat
  P : Nat → Set
  law : ∀ n → n ≡ zero
  use : P zero → Nat

test : ∀ a → P (act %s) → Nat
test a p = helper
  where
    helper : Nat
    helper with %s ← act a rewrite law %s = use p
|}
          index name name
      in
      accepts ~bare:true (source "a" "n");
      rejects ~bare:true (source "(suc a)" "n") "!=< P 0";
      rejects ~bare:true (source "a" "p") "Nat !=< P 0");
  it "should return distinct free levels in reverse order of first use"
    (fun () ->
      let bound = Term.explicit "x" in
      let body =
        Term.Lam
          (bound, Term.App (Term.Var 0, Term.App (Term.Var 1, Term.Var 3)))
      in
      let term = Term.App (Term.Var 2, Term.App (body, Term.Var 1)) in
      Test.assert_eq ~expected:[ 1; 2; 0 ] (Abstraction.free_levels 3 term);
      Test.assert_eq ~expected:[]
        (Abstraction.free_levels 0 (Term.Lam (bound, Term.Var 0))));
  it "should compare partial arguments across shared and intervening binders"
    (fun () ->
      let source argument =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

const : Nat → Nat → Nat
const n x = n

postulate
  F : ({k : Nat} → Nat → Nat) → Nat → Nat
  law : ∀ n → F (λ {k} x → n) ≡ (λ x → x)

test : ∀ (n : Nat) → (λ x → suc (F (λ {k} → const %s) x)) ≡ suc
test n rewrite law n = refl
|}
          argument
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "k") "!=<";
      rejects ~bare:true (source "x") "!=<");
  it "should compare a partial environment operation with a variable" (fun () ->
      let source offset =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

Env = Nat → Nat
extend : Env → Nat → Env
extend ρ a zero = a
extend ρ a (suc n) = ρ n
drop : Env → Env
drop ρ n = ρ %s

postulate
  act : Env → Nat
  law : ∀ ρ → act ρ ≡ zero

test : ∀ ρ a → act (drop (extend ρ a)) ≡ zero
test ρ a rewrite law ρ = refl
|}
          offset
      in
      accepts ~bare:true (source "(suc n)");
      rejects ~bare:true (source "(suc (suc n))") "!=<");
  it "should compare a partial function that splits before its final argument"
    (fun () ->
      let source n =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
repeat : (Nat → Nat) → Nat → Nat → Nat
repeat f zero x = x
repeat f (suc n) x = f (repeat f n x)
postulate
  F : (Nat → Nat) → Nat
  law : F (λ x → x) ≡ zero
test : F (repeat suc |}
        ^ n ^ {|) ≡ zero
test rewrite law = refl
|}
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "(suc zero)") "!=<");
  it "should compare partial arguments on a fresh variable before rewriting"
    (fun () ->
      let source offset =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.Equality using (_≡_; refl)

wrap : (Nat → Nat) → Nat → Nat
wrap f x = f x
shift : Nat → Nat → Nat
shift k x = k + x

postulate
  act : (Nat → Nat) → Nat → Nat
  unit : ∀ n → act (shift zero) n ≡ n

test : ∀ n → act (wrap (shift %s)) n ≡ n
test n rewrite unit n = refl
|}
          offset
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "(suc zero)") "!=<");
  it "should rewrite through the ordered projections of one eta record"
    (fun () ->
      let source eta lhs rhs =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record R : Set where
  %s
  constructor pair
  field
    a b : Nat
open R using (a; b)

postulate
  f : R → Nat
  lemma : (r : R) → f %s ≡ zero

test : (r s : R) → Nat → f %s ≡ zero
test r s rewrite lemma r = λ _ → refl
|}
          eta lhs rhs
      in
      let expanded = "(pair (a r) (b r))" in
      accepts ~bare:true (source "" "r" expanded);
      accepts ~bare:true (source "" expanded "r");
      List.iter
        (fun attempt -> rejects ~bare:true attempt "!=<")
        [
          source "no-eta-equality" "r" expanded;
          source "" "r" "(pair (b r) (a r))";
          source "" "r" "(pair (a r) (b s))";
        ]);
  let not = "not : Bool → Bool\nnot true = false\nnot false = true\n" in
  it "should ensure that the goal is generalized over the value" (fun () ->
      accepts
        (not
       ^ {|
involutive : (f : ℕ → Bool) (n : ℕ) → not (not (f n)) ≡ f n
involutive f n with f n
... | true = refl
... | false = refl
|}
        );
      (* Without the abstraction the goal does not compute. *)
      rejects
        (not
       ^ {|
involutive : (f : ℕ → Bool) (n : ℕ) → not (not (f n)) ≡ f n
involutive f n = refl
|}
        )
        "!=<");
  it "should ensure that later arguments are generalized too" (fun () ->
      accepts
        (not
       ^ {|
lemma : (f : ℕ → Bool) (n : ℕ) → f n ≡ true → not (f n) ≡ false
lemma f n p with f n
lemma f n p | true = refl
lemma f n () | false
|}
        ));
  it "should ensure that the equation can be kept" (fun () ->
      let use = "use : (b : Bool) → b ≡ true → ℕ\nuse b p = 1\n" in
      accepts
        (use
       ^ {|
decide : (f : ℕ → Bool) (n : ℕ) → ℕ
decide f n with f n in eq
... | true = use (f n) eq
... | false = 0
|}
        );
      (* The equation relates the value to the pattern it was matched with. *)
      rejects
        (use
       ^ {|
decide : (f : ℕ → Bool) (n : ℕ) → ℕ
decide f n with f n in eq
... | true = 0
... | false = use (f n) eq
|}
        )
        "!=<");
  let indexed =
    {|
data Indexed (x : ℕ) : Set where
  tag : Indexed x
mark : (x : ℕ) → Indexed x
mark x = tag
|}
  in
  it "should abstract overlapping with expressions from right to left"
    (fun () ->
      let source expressions result =
        indexed ^ "test : (x : ℕ) → Indexed (suc x)\ntest x with " ^ expressions
        ^ "\n... | m | n = mark " ^ result ^ "\n"
      in
      accepts (source "suc x | x" "(suc n)");
      rejects (source "suc x | x" "m") "!=<";
      accepts (source "x | suc x" "n");
      rejects (source "x | suc x" "(suc m)") "!=<");
  it "should generalize later parameters and keep earlier equation endpoints"
    (fun () ->
      accepts
        (indexed
       ^ {|
test : (x : ℕ) → Indexed (suc x) → Indexed x
test x p with suc x in eq | x
... | m | n = mark n
  where
  argument : Indexed (suc n)
  argument = p
  endpoint : suc x ≡ m
  endpoint = eq
|}
        ));
  it "should abstract a later equation over the earlier pattern" (fun () ->
      let source endpoint =
        indexed
        ^ {|
test : (x : ℕ) → Indexed (suc x)
test x with x | suc x in eq
... | m | n = mark n
  where
  check : suc |}
        ^ endpoint ^ " ≡ n\n  check = eq\n"
      in
      accepts (source "m");
      rejects (source "x") "!=<");
  it "should ensure that several values and nested abstractions work" (fun () ->
      accepts
        {|
count : (f : ℕ → Bool) (m n : ℕ) → ℕ
count f m n with f m | f n
... | true | true = 2
... | true | false = 1
... | false | true = 1
... | false | false = 0
depth : ℕ → ℕ → ℕ
depth m n with m
... | zero = 0
... | suc k with n
...   | zero = 1
...   | suc _ = 2
a : depth 3 0 ≡ 1
a = refl
b : depth 3 9 ≡ 2
b = refl
|})
