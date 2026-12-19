let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let run () =
  describe "termination clause reduction" @@ fun it ->
  it "should compare the recursive operand of a reflected dictionary field"
    (fun () ->
      let source ?(second = false) argument =
        let fields, extra =
          if second then ("first show", "vArg (con (quote suc) []) ∷ ")
          else ("show", "")
        in
        Printf.sprintf
          {|
module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (_,_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using
  (Arg; arg; arg-info; visible; instance′; modality; relevant; quantity-ω;
   bindTC; quoteTC; declareDef; defineFun; clause; con; def; var; lit; nat)
record Show (A : Set) : Set where
  constructor mk
  field %s : A → Nat
open Show {{...}}

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
iArg : {A : Set} → A → Arg A
iArg = arg (arg-info instance′ (modality relevant quantity-ω))

unquoteDecl dict worker =
  bindTC (quoteTC (Show Nat)) λ t →
  bindTC (declareDef (iArg dict) t) λ _ →
  bindTC (quoteTC (Nat → Nat)) λ s →
  bindTC (declareDef (vArg worker) s) λ _ →
  bindTC (defineFun dict (clause [] [] (con (quote mk) (%svArg (def worker []) ∷ [])) ∷ [])) λ _ →
  defineFun worker
    (clause [] (vArg (con (quote zero) []) ∷ []) (lit (nat 0)) ∷
     clause (("n" , vArg (def (quote Nat) [])) ∷ [])
            (vArg (con (quote suc) (vArg (var 0) ∷ [])) ∷ [])
            (con (quote suc) (vArg (def (quote show) (vArg (%s) ∷ [])) ∷ [])) ∷ [])

ok : show 2 ≡ 2
ok = refl
|}
          fields extra argument
      in
      List.iter
        (fun second ->
          accepts ~bare:true (source ~second "var 0 []");
          rejects ~bare:true
            (source ~second "con (quote suc) (vArg (var 0 []) ∷ [])")
            "termination checking failed for worker")
        [ false; true ]);
  it "should follow a recursive call through a found instance's field"
    (fun () ->
      let class_ definitions =
        {|
record Eq (A : Set) : Set where
  field _==_ : A → A → Bool
open Eq {{...}}

_&&_ : Bool → Bool → Bool
false && _ = false
true && y = y
|}
        ^ definitions
      in
      let by_copatterns recursive =
        class_
          ({|
instance
  eqList : {A : Set} → {{Eq A}} → Eq (List A)
  _==_ {{eqList}} [] [] = true
  _==_ {{eqList}} (x ∷ xs) (y ∷ ys) = (x == y) && |}
         ^ recursive ^ "\n  _==_ {{eqList}} _ _ = false\n")
      in
      (* Agda reads [xs == ys] as [eqList .== xs ys], a call of the
         field's clauses on smaller lists. *)
      accepts (by_copatterns "(xs == ys)");
      accepts (by_copatterns "(_==_ {{eqList}} xs ys)");
      accepts (by_copatterns "((y ∷ ys) == xs)");
      accepts (by_copatterns "((x ∷ xs) == ys)");
      rejects (by_copatterns "((x ∷ xs) == (y ∷ ys))") "failed for eqList:";
      (* A record expression is no clause of the field: the call goes to
         [eqList], which does not decrease. *)
      rejects
        (class_
           {|
mutual
  instance
    eqList : {A : Set} → {{Eq A}} → Eq (List A)
    eqList = record { _==_ = go }

  go : {A : Set} → {{Eq A}} → List A → List A → Bool
  go (x ∷ xs) (y ∷ ys) = (x == y) && (xs == ys)
  go _ _ = false
|})
        (* Pinned Agda names both, [eqList] first. *)
        "failed for eqList:";
      (* The clauses of two fields call each other on a smaller list. *)
      accepts
        {|
record Two (A : Set) : Set where
  field
    one : A → Bool
    two : A → Bool
open Two {{...}}

instance
  twoList : {A : Set} → {{Two A}} → Two (List A)
  one {{twoList}} [] = true
  one {{twoList}} (x ∷ xs) = two xs
  two {{twoList}} [] = false
  two {{twoList}} (x ∷ xs) = one (x ∷ xs)
|});
  it "should reduce a path call selecting a non-recursive clause" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source tag =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
data Z : Set where
  pos neg : Nat → Z
p : Z → zero ≡ zero
p (pos n) i = zero
p (neg n) i = p (|}
        ^ tag ^ " (suc n)) i\n"
      in
      accepts ~bare:true ~options (source "pos");
      rejects ~bare:true ~options (source "neg")
        "termination checking failed for p");
  it "should split an eta record returned by a blocked recursive call"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source record clause call =
        "open import Agda.Builtin.Nat\n" ^ record
        ^ "\nf : Nat → Point → Point\nf 0 x = x\n" ^ clause
        ^ "\nf (suc (suc n)) x = " ^ call ^ "\n"
      in
      let pair =
        {|
open import Agda.Builtin.Sigma
Point : Set
Point = Σ Nat (λ _ → Nat)
|}
      in
      let swap = "f 1 (x , y) = (y , x)" in
      let nested = "f 1 (f (suc n) x)" in
      let reject program =
        rejects ~bare:true ~options program "termination checking failed for f"
      in
      accepts ~bare:true ~options (source pair swap nested);
      accepts ~bare:true ~options
        (source pair "f 1 (x , y) = (zero , zero)" "f 1 (f (suc (suc n)) x)");
      reject (source pair swap "f 1 (f (suc (suc n)) x)");
      reject (source pair swap "f 2 (f (suc n) x)");
      reject
        (source pair "f 1 (zero , y) = (zero , y)\nf 1 (suc a , y) = (a , y)"
           nested);
      reject
        (source
           {|
record Point : Set where
  no-eta-equality
  pattern
  constructor _,,_
  field a b : Nat
|}
           "f 1 (x ,, y) = (y ,, x)" nested));
  it "should reduce away a call that selects a non-recursive clause" (fun () ->
      (* Agda's [tryReduceNonRecursiveClause]. Pinned Agda 2.8.0 accepts each
         of these: the arguments select a clause that mentions no function
         of the component, by a constructor, a literal, a string, through a
         let, or through an eta record split on a variable. *)
      accepts
        {|f : ℕ → ℕ
f zero = 0
f (suc zero) = 0
f (suc (suc n)) = f 0
f′ : ℕ → ℕ
f′ zero = 0
f′ (suc zero) = 0
f′ (suc (suc n)) = f′ (suc zero)
g : Bool → ℕ
g true = g false
g false = 0
l : List ℕ → ℕ
l [] = 0
l (x ∷ xs) = l []
three : ℕ → ℕ
three 3 = three 5
three _ = 0
lets : ℕ → ℕ
lets zero = let y = 1 in y
lets (suc n) = lets zero
|};
      accepts ~bare:true
        {|module M where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.String
open import Agda.Builtin.Sigma
s : String → ℕ
s "a" = s "b"
s _ = 0
p : ℕ → Σ ℕ (λ _ → ℕ) → ℕ
p zero (a , b) = a
p (suc n) q = p zero q
|};
      (* The clause selected is recursive, or the literal selects the same
         clause again. *)
      rejects
        {|f : ℕ → ℕ
f zero = 0
f (suc zero) = 0
f (suc (suc zero)) = 0
f (suc (suc (suc n))) = f 3
|}
        "termination checking failed for f";
      rejects "g : List ℕ → ℕ\ng [] = 0\ng (x ∷ xs) = g (0 ∷ [])\n"
        "termination checking failed for g";
      rejects ~bare:true
        {|module M where
open import Agda.Builtin.Nat renaming (Nat to ℕ)
open import Agda.Builtin.String
s : String → ℕ
s "a" = s "a"
s _ = 0
|}
        "termination checking failed for s";
      (* An argument stuck on a variable selects no clause. *)
      rejects "f : ℕ → ℕ\nf zero = 0\nf (suc n) = f (suc n) + 0\n"
        "termination checking failed for f");
  it "should keep the calls of an argument where the clause uses it" (fun () ->
      (* Pinned Agda 2.8.0 accepts the first, where the selected clause drops
         the argument holding the call, and rejects the second. *)
      accepts
        "f : ℕ → ℕ → ℕ\nf zero y = zero\nf (suc x) y = f zero (f (suc x) y)\n";
      rejects
        "f : ℕ → ℕ → ℕ\nf zero y = y\nf (suc x) y = f zero (f (suc x) y)\n"
        "termination checking failed for f");
  it "should reduce an argument only through confirmed functions" (fun () ->
      (* [h] is in no cycle, so its termination is confirmed and [h n]
         reduces to [0], which selects [g zero], a recursive clause. In the
         second group the inner [f zero] reduces away, but the outer call's
         argument mentions the unconfirmed [f], so it selects no clause.
         Pinned Agda 2.8.0 rejects both. *)
      rejects
        {|mutual
  f : ℕ → ℕ
  f zero = 0
  f (suc n) = g (h n)
  h : ℕ → ℕ
  h n = 0
  g : ℕ → ℕ
  g zero = f 1
  g (suc n) = 0
|}
        "termination checking failed";
      rejects "f : ℕ → ℕ\nf zero = 0\nf (suc n) = f (f zero)\n"
        "termination checking failed for f";
      (* The clause that [f0 (suc (f2 zero))] selects binds its field in a
         local definition that its right side does not use, so the inner
         call disappears with it. Pinned Agda 2.8.0 accepts this. *)
      accepts
        {|mutual
  f0 : ℕ → ℕ
  f0 zero = f0 (suc (f2 zero))
  f0 (suc x) = zero
  f2 : ℕ → ℕ
  f2 zero = f0 zero
  f2 (suc x) = f2 x
|};
      (* Generated cases 292 and 553: a confirmed function in another
         component reduces, so the call selects a non-recursive clause. *)
      accepts
        {|f0 : ℕ → ℕ
f1 : ℕ → ℕ
f2 : ℕ → ℕ
f0 zero = (f1 zero)
f0 (suc x) = x
f1 zero = (zero + zero)
f1 (suc x) = x
f2 zero = (f2 (suc (f0 zero)))
f2 (suc zero) = (suc zero)
f2 (suc (suc x)) = (f2 x)
|})
