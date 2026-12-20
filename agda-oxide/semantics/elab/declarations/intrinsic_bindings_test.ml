let accepts, rejects = Source_cases.(accepts, rejects)

let nat, bool, equality, strict_type =
  Pragmas_builtin_sources_test.(nat, bool, equality, strict_type)

let register it =
  it "should distinguish the first name words of constructors of one datatype"
    (fun () ->
      let header =
        {|
open import Agda.Builtin.Reflection
open import Agda.Builtin.Word
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Equality
open import Agda.Builtin.Sigma

first second : Name → Nat
first x = primWord64ToNat (fst (primQNameToWord64s x))
second x = primWord64ToNat (snd (primQNameToWord64s x))

data Flag : Set where
  on off : Flag
data State : Set where
  ready : State

module Choose where
  data Local : Set where
    left right : Local
module Alias = Choose

|}
      in
      accepts ~bare:true
        (header
       ^ {|
a : (first (quote on) == first (quote off)) ≡ false
a = refl
b : (first (quote off) == first (quote on)) ≡ false
b = refl
c : (first (quote on) == first (quote on)) ≡ true
c = refl
|}
        );
      let reject goal =
        rejects ~bare:true
          (header ^ "wrong : " ^ goal ^ "\nwrong = refl\n")
          "!="
      in
      reject "(first (quote on) == first (quote off)) ≡ true";
      reject "(second (quote on) == second (quote off)) ≡ false";
      reject "first (quote on) ≡ 0";
      reject "(first (quote on) == first (quote ready)) ≡ true";
      reject "(first (quote Alias.left) == first (quote Alias.right)) ≡ true";
      (* The first word alone cannot distinguish arbitrary globals or copies. *)
      reject "(first (quote on) == first (quote ready)) ≡ false";
      reject "(first (quote Alias.left) == first (quote Alias.right)) ≡ false");
  it "should reduce a diagonal name-word proof only through reflexivity"
    (fun () ->
      let source step =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool; false; true)
open import Agda.Builtin.Nat using (Nat; zero; suc; _==_)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Word using (Word64; primWord64ToNat)
open import Agda.Builtin.Word.Properties using (primWord64ToNatInjective)
open import Agda.Builtin.Reflection using (primQNameToWord64s)
open import Agda.Builtin.Sigma using (fst)

data Empty : Set where
T : Bool → Set
T true = ⊤
T false = Empty

map : ∀ {a} {A : Set a} {b} {B : Set b} (f : A → B) {x y} → x ≡ y → f x ≡ f y
map f refl = %s

same : ∀ m n → T (m == n) → m ≡ n
same zero zero _ = refl
same (suc m) (suc n) p = map suc (same m n p)

w : Word64
w = fst (primQNameToWord64s (quote Nat))

lemma : w ≡ w
lemma = primWord64ToNatInjective w w (same (primWord64ToNat w) (primWord64ToNat w) tt)

law : lemma ≡ refl
law = refl
|}
          step
      in
      accepts ~bare:true (source "refl");
      rejects ~bare:true (source "stopped where postulate stopped : _") "!=<");
  it "should ensure that an arithmetic builtin must satisfy its equations"
    (fun () ->
      let plus = "_+_ : N → N → N\nz + n = n\ns m + n = s (m + n)\n" in
      accepts ~bare:true
        (nat ^ equality ^ plus
       ^ "{-# BUILTIN NATPLUS _+_ #-}\na : (20 + 22) ≡ 42\na = refl\n");
      (* Any other function would make literals compute differently from clauses. *)
      rejects ~bare:true
        (nat ^ "bad : N → N → N\nbad m n = z\n{-# BUILTIN NATPLUS bad #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "bad : N → N → N\n\
          bad z n = n\n\
          bad (s m) n = bad m n\n\
          {-# BUILTIN NATPLUS bad #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat ^ "one : N → N\none n = n\n{-# BUILTIN NATPLUS one #-}\n")
        "does not have the type of the builtin";
      rejects ~bare:true
        (nat ^ plus
       ^ "{-# BUILTIN NATPLUS _+_ #-}\n{-# BUILTIN NATTIMES _+_ #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "_*_ : N → N → N\n\
          z * n = z\n\
          s m * n = n\n\
          {-# BUILTIN NATTIMES _*_ #-}\n")
        "needs the builtin NATPLUS first";
      rejects ~bare:true
        ("data N : Set where\n  z : N\n  s : N → N\n" ^ plus
       ^ "{-# BUILTIN NATPLUS _+_ #-}\n")
        "needs the builtin NATURAL first");
  it "should accept either recursion argument and summand order for arithmetic"
    (fun () ->
      let plus =
        {|_+_ : N → N → N
m + z = m
m + s n = s (m + n)
{-# BUILTIN NATPLUS _+_ #-}
|}
      in
      let check_times clauses =
        accepts ~bare:true
          (nat ^ equality ^ plus ^ "_*_ : N → N → N\n" ^ clauses
         ^ "{-# BUILTIN NATTIMES _*_ #-}\na : (6 * 7) ≡ 42\na = refl\n")
      in
      check_times "z * n = z\ns m * n = (m * n) + n\n";
      check_times "m * z = z\nm * s n = m + (m * n)\n";
      check_times "m * z = z\nm * s n = (m * n) + m\n";
      rejects ~bare:true
        (nat ^ plus
       ^ {|bad : N → N → N
bad m z = z
bad m (s n) = bad m n + n
{-# BUILTIN NATTIMES bad #-}
|}
        )
        "does not satisfy the defining equations");
  it "should reject subtraction that misses a defining equation" (fun () ->
      (* Agda reports [1 != 0] for both. *)
      rejects ~bare:true
        (nat
       ^ "_-_ : N → N → N\n\
          z - m = s z\n\
          s n - z = s n\n\
          s n - s m = n - m\n\
          {-# BUILTIN NATMINUS _-_ #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "_-_ : N → N → N\n\
          n - z = n\n\
          z - s m = s z\n\
          s n - s m = n - m\n\
          {-# BUILTIN NATMINUS _-_ #-}\n")
        "does not satisfy the defining equations");
  it "should accept subtraction that matches the first argument first"
    (fun () ->
      accepts ~bare:true
        (nat ^ equality
       ^ {|_∸_ : N → N → N
z ∸ n = z
s m ∸ z = s m
s m ∸ s n = m ∸ n
{-# BUILTIN NATMINUS _∸_ #-}
a : (7 ∸ 2) ≡ 5
a = refl
b : (2 ∸ 7) ≡ 0
b = refl
|}
        );
      rejects ~bare:true
        (nat
       ^ {|bad : N → N → N
bad z n = z
bad (s m) z = m
bad (s m) (s n) = bad m n
{-# BUILTIN NATMINUS bad #-}
|}
        )
        "does not satisfy the defining equations");
  it "should ensure that division helpers are verified like the other builtins"
    (fun () ->
      let div =
        "div-helper : N → N → N → N → N\n\
         div-helper k m z j = k\n\
         div-helper k m (s n) z = div-helper (s k) m n m\n\
         div-helper k m (s n) (s j) = div-helper k m n j\n"
      in
      accepts ~bare:true
        (nat ^ equality ^ div
       ^ "{-# BUILTIN NATDIVSUCAUX div-helper #-}\n\
          a : div-helper 0 2 17 2 ≡ 5\n\
          a = refl\n");
      (* A function that ignores its arguments would disagree with the kernel's
     division on literals. *)
      rejects ~bare:true
        (nat
       ^ "bad : N → N → N → N → N\n\
          bad k m n j = z\n\
          {-# BUILTIN NATDIVSUCAUX bad #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat ^ div ^ "{-# BUILTIN NATMODSUCAUX div-helper #-}\n")
        "does not satisfy the defining equations";
      rejects ~bare:true
        (nat
       ^ "two : N → N → N\ntwo m n = n\n{-# BUILTIN NATDIVSUCAUX two #-}\n")
        "does not have the type of the builtin");
  it "should ensure that comparisons need the booleans" (fun () ->
      let equal =
        "_==_ : N → N → B\nz == z = tt\ns m == s n = m == n\n_ == _ = ff\n"
      in
      accepts ~bare:true
        (nat ^ bool ^ equality ^ equal
       ^ "{-# BUILTIN NATEQUALS _==_ #-}\n\
          a : (7 == 7) ≡ tt\n\
          a = refl\n\
          b : (7 == 8) ≡ ff\n\
          b = refl\n");
      rejects ~bare:true
        (nat ^ bool ^ equal ^ "{-# BUILTIN NATLESS _==_ #-}\n")
        "does not satisfy the defining equations";
      (* Each defining equation is checked, as Agda also rejects these. *)
      let comparison name clauses =
        rejects ~bare:true
          (nat ^ bool ^ "f : N → N → B\n" ^ clauses ^ "{-# BUILTIN " ^ name
         ^ " f #-}\n")
          "does not satisfy the defining equations"
      in
      comparison "NATEQUALS"
        "f z z = ff\nf z (s n) = ff\nf (s m) z = ff\nf (s m) (s n) = f m n\n";
      comparison "NATEQUALS"
        "f z z = tt\nf z (s n) = tt\nf (s m) z = ff\nf (s m) (s n) = f m n\n";
      comparison "NATEQUALS"
        "f z z = tt\nf z (s n) = ff\nf (s m) z = tt\nf (s m) (s n) = f m n\n";
      comparison "NATLESS"
        "f z z = ff\nf z (s n) = tt\nf (s m) z = tt\nf (s m) (s n) = f m n\n";
      comparison "NATLESS"
        "f z z = ff\nf z (s n) = ff\nf (s m) z = ff\nf (s m) (s n) = f m n\n";
      rejects ~bare:true
        "data B : Set where\n  a b c : B\n{-# BUILTIN BOOL B #-}\n"
        "BOOL needs exactly two constructors";
      rejects ~bare:true
        "data B : Set₁ where\n  a b : B\n{-# BUILTIN BOOL B #-}\n"
        "BOOL needs exactly two constant constructors in Set";
      rejects ~bare:true
        "data B : Set where\n\
        \  ff tt : B\n\
         {-# BUILTIN BOOL B #-}\n\
         {-# BUILTIN TRUE tt #-}\n\
         {-# BUILTIN FALSE tt #-}\n"
        "TRUE and FALSE need different constructors";
      rejects ~bare:true
        "data B : Set where\n\
        \  ff tt : B\n\
         data C : Set where\n\
        \  c : C\n\
         {-# BUILTIN BOOL B #-}\n\
         {-# BUILTIN TRUE c #-}\n"
        "TRUE needs a constructor of BOOL");
  it "should check the telescope and reduction rule of strict primitives"
    (fun () ->
      let safe = "{-# OPTIONS --safe #-}\n" in
      accepts ~options:safe
        {|
open import Agda.Builtin.Strict

closed : primForce 2 suc ≡ 3
closed = refl

lemma : ∀ (x : ℕ) → primForce x suc ≡ suc x
lemma x = primForceLemma x suc
|};
      rejects ~options:safe
        {|
open import Agda.Builtin.Strict

neutral : ∀ (x : ℕ) → primForce x suc ≡ suc x
neutral x = refl
|}
        "!=";
      rejects ~options:safe "primitive\n  bogus : ℕ\n"
        "unsupported: primitive bogus";
      rejects ~options:safe "primitive\n  primForce : ℕ\n"
        "primForce does not have the type of the primitive";
      rejects "postulate\n  primForce : ℕ\nprimitive\n  primForceLemma : ℕ\n"
        "primForceLemma needs primForce in scope";
      rejects ~options:safe
        ("open import Agda.Primitive using (Level)\n"
       ^ "primitive\n  primForce : "
       ^ "∀ {a b : Level} {A : Set a} (B : A → Set b) (x : A) → ((y : A) → B \
          y) → B x\n")
        "primForce does not have the type of the primitive";
      rejects ~options:safe
        ("open import Agda.Primitive using (Level)\n"
       ^ "primitive\n  primForce : " ^ strict_type ^ "\n  primForceLemma : "
       ^ strict_type ^ "\n")
        "primForceLemma does not have the type of the primitive";
      rejects ~options:safe
        "module Inside (X : Set) where\n  primitive\n    primForce : X\n"
        "primitive declarations in a parameterized context";
      rejects ~options:safe "primitive\n  primForce = 1\n"
        "only explicit relevant type signatures can declare primitives");
  it "should require an identity constructor for the strict lemma" (fun () ->
      let force =
        "open import Agda.Primitive using (Level)\nprimitive\n  primForce : "
        ^ strict_type ^ "\n"
      in
      let equality =
        "data Eq {a : Level} {A : Set a} (x : A) : A → Set a where\n"
      in
      let lemma =
        {|
{-# BUILTIN EQUALITY Eq #-}
primitive
  primForceLemma : ∀ {a b : Level} {A : Set a} {B : A → Set b}
    (x : A) (f : (y : A) → B y) → Eq (primForce x f) (f x)
|}
      in
      accepts ~bare:true (force ^ equality ^ "  same : Eq x x\n" ^ lemma);
      rejects ~bare:true
        (force ^ equality ^ "  fake : (y : A) → Eq x y\n" ^ lemma)
        "wrong type of constructor of EQUALITY")
