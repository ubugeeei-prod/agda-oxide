let accepts, rejects = Source_cases.(accepts, rejects)
let run = Metaprograms_sources_test.run

let register it =
  it "should let the index determine a constructor proof macro" (fun () ->
      let source n =
        Metaprograms_sources_test.header
        ^ {|
macro
  prove : Term → TC ⊤
  prove h = bindTC (withNormalisation true (inferType h)) λ where
    (def _ _) → unify h (con (quote refl) [])
    _ → typeError []
data Pack : Set where
  pack : (n : ℕ) → n ≡ zero → Pack
index : Pack → ℕ
index (pack n _) = n
postulate project : (p : Pack) → index p ≡ index p
|}
        ^ "goal : " ^ n ^ " ≡ " ^ n ^ "\ngoal = project (pack _ prove)\n"
      in
      accepts (source "zero");
      rejects (source "1") "!=");
  it "should count generated slots before adding pattern fields" (fun () ->
      let source head endpoint =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote |}
        ^ head
        ^ {|) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
data Tag (n : Nat) : Set where
  tag : Nat → Tag n
postulate choose : (n : Nat) → Tag n
test : ∀ {n} → (n ≡ n → ⊤) → n ≡ |}
        ^ endpoint ^ {|
test {n} f with choose n
test f | tag k = probe
|}
      in
      accepts ~bare:true (source "_≡_" "n");
      rejects ~bare:true (source "_≡_" "suc n") "!=<";
      rejects ~bare:true (source "Nat" "n") "wrong head");
  it "should use the predicate before splitting a with-function argument"
    (fun () ->
      let source family body =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
|}
        ^ family
        ^ {|
neg : Set → Set
neg X = X → ⊤
data D (P : Nat → Set) : Set where
  pack : (k : Nat) → neg (P k) → D P
|}
        ^ body
      in
      let fixed = "alias : Nat → Set\nalias n = n ≡ n\n" in
      let applied =
        {|
postulate see : Nat → D (λ k → alias k)
test : Nat → ⊤
test n with see n
... | pack k f = f probe
|}
      in
      accepts ~bare:true (source fixed applied);
      rejects ~bare:true
        (source "alias : Nat → Set\nalias n = n ≡ suc n\n" applied)
        "!=<";
      rejects ~bare:true
        (source
           {|
alias : Nat → Nat → Set
alias zero k = k ≡ k
alias (suc n) k = k ≡ k
|}
           {|
postulate see : (n : Nat) → D (λ k → alias n k)
test : Nat → ⊤
test n with see n
test zero | pack k f = f probe
test (suc _) | pack k f = f refl
|})
        "withheld reflection");
  it "should discharge trial instances without catching a delayed mismatch"
    (fun () ->
      let source n action expected =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (zero; suc) renaming (Nat to ℕ)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Reflection using (Arg; arg; arg-info; modality; visible; relevant; quantity-ω; def; con; lit; nat; unify; catchTC; bindTC; typeError)
vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))
record Key (A : Set) : Set where
  field read : A → ℕ
open Key {{...}} using (read)
instance
  key : Key ℕ
  key .read x = x
same : ∀ {A : Set} {{k : Key A}} (x : A) → read x ≡ 0 → ℕ
same x eq = 7
test : ℕ
test = unquote λ h →
  let attempt = unify h (def (quote same) (vArg (lit (nat %s)) ∷ vArg (con (quote refl) []) ∷ []))
      fallback = unify h (lit (nat 8))
  in %s
good : test ≡ %s
good = refl
|}
          n action expected
      in
      let direct = "catchTC attempt fallback" in
      let discard =
        "catchTC (bindTC (catchTC attempt (typeError [])) (λ _ → typeError \
         [])) fallback"
      in
      accepts ~bare:true (source "0" direct "7");
      rejects ~bare:true (source "1" direct "8") "leaves constraints";
      accepts ~bare:true (source "0" discard "8"));
  it "should preserve a shared endpoint inferred from the following proof"
    (fun () ->
      let source arguments =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType; reduce; arg)

id : Nat → Nat
id n = n
step : (x : Nat) → {y z : Nat} → y ≡ z → x ≡ y → x ≡ z
step x refl refl = refl
stop : (x : Nat) → x ≡ x
stop x = refl
inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) (_ ∷ _ ∷ _ ∷ arg _ (def (quote id) _) ∷ [])) h =
  unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong endpoint" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
test : ∀ n → n ≡ n
test n = step n %s probe
|}
          arguments
      in
      accepts ~bare:true (source "(stop (id n))");
      rejects ~bare:true (source "(stop n)") "wrong endpoint";
      rejects ~bare:true (source "{y = n} (stop (id n))") "wrong endpoint");
  it "should quote a named instance without unfolding its numeric field"
    (fun () ->
      let source name =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType; arg)

record Source : Set where
  field value : Nat
open Source {{...}} using (value)
instance
  source : Source
  source = record { value = zero }
f : ∀ {a} {A : Set a} {{s : Source}} → A → A
f n = n
macro
  inspect : Term → Term → TC ⊤
  inspect (def _ (_ ∷ _ ∷ arg _ (def (quote %s) []) ∷ _ ∷ [])) h = unify h (con (quote refl) [])
  inspect _ h = typeError (strErr "wrong instance" ∷ [])
test : zero ≡ zero
test = inspect (f zero)
|}
          name
      in
      accepts ~bare:true (source "source");
      rejects ~bare:true (source "f") "wrong instance");
  it "should constrain constructor parameters through dependent application"
    (fun () ->
      let source index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote _≡_) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
infixr -20 _$_
_$_ : ∀ {a b} {A : Set a} {B : A → Set b} → (∀ x → B x) → ∀ x → B x
f $ x = f x
data Box (a b : Nat) : Set where
  pack : (k : Nat) → k ≡ b → Box a b
test : ∀ n → Box n n
test n = pack %s $ probe
|}
          index
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "(suc n)") "!=");
  it "should learn a shared relation index from a later equality proof"
    (fun () ->
      let source target =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

data Rel (a : Nat) : Nat → Set where
  same : Rel a a
inspect : Term → Term → TC ⊤
inspect (def (quote Rel) (_ ∷ _ ∷ [])) h = unify h (con (quote same) [])
inspect _ h = typeError (strErr "wrong goal" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
join : ∀ {a b c} → Rel a b → b ≡ c → Rel a c
join r refl = r
test : ∀ n → Rel n %s
test n = join probe refl
|}
          target
      in
      accepts ~bare:true (source "n");
      rejects ~bare:true (source "(suc n)") "!=");
  it "should retain the proof head of a nested rewrite helper" (fun () ->
      let source head spine =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote %s) %s) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
test : (a b : Nat) → a ≡ b → a ≡ b
test a b p with p
... | q rewrite p = probe
|}
          head spine
      in
      accepts ~bare:true (source "_≡_" "_");
      rejects ~bare:true (source "Nat" "_") "wrong head";
      rejects ~bare:true (source "_≡_" "(_ ∷ _)") "withheld reflection");
  it "should expose a projected constructor field after an explicit index"
    (fun () ->
      let source head spine index =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

record Order : Set₁ where
  field rel : Nat → Nat → Set
open Order {{...}} using (rel)
instance
  order : Order
  order = record { rel = _≡_ }
inspect : Term → Term → TC ⊤
inspect (def (quote %s) %s) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
data Box (n : Nat) : Set where
  box : (m : Nat) → rel n m → Box n
test : ∀ n → Box n
test n = box %s probe
|}
          head spine index
      in
      accepts ~bare:true (source "Order.rel" "_" "n");
      rejects ~bare:true (source "_≡_" "_" "n") "wrong head";
      rejects ~bare:true (source "Order.rel" "_" "(suc n)") "!=";
      rejects ~bare:true
        (source "Order.rel" "(_ ∷ _)" "n")
        "withheld reflection");
  it "should expose the projected annotation of a captured let binding"
    (fun () ->
      let source head spine =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

record Order : Set₁ where
  field rel : Nat → Nat → Set
open Order {{...}} using (rel)
instance
  order : Order
  order = record { rel = _≡_ }
inspect : Term → Term → TC ⊤
inspect (def (quote %s) %s) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
test : ∀ n → n ≡ n
test n =
  let p : rel n n
      p = probe
  in p
|}
          head spine
      in
      accepts ~bare:true (source "Order.rel" "_");
      rejects ~bare:true (source "_≡_" "_") "wrong head";
      rejects ~bare:true (source "Order.rel" "(_ ∷ _)") "withheld reflection");
  it "should retain only the proof head when an earlier index was refined"
    (fun () ->
      let source head spine pattern other =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

data Proof : Nat → Set where
  ok : Proof zero
inspect : Term → Term → TC ⊤
inspect (def (quote %s) %s) h = unify h (con (quote ok) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
supply : (n : Nat) → Proof n → Nat
supply n p = n
test : Nat → Nat
test n@%s = supply n probe
test %s = zero
|}
          head spine pattern other
      in
      accepts ~bare:true (source "Proof" "_" "zero" "(suc _)");
      rejects ~bare:true (source "Proof" "_" "(suc _)" "zero") "!=";
      rejects ~bare:true (source "Nat" "_" "zero" "(suc _)") "wrong head";
      rejects ~bare:true
        (source "Proof" "(_ ∷ _)" "zero" "(suc _)")
        "withheld reflection");
  it "should recover the next proof domain of a function field after with"
    (fun () ->
      let source head =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

inspect : Term → Term → TC ⊤
inspect (def (quote %s) _) h = unify h (con (quote refl) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
data Step : Set where
  step : ((n : Nat) → n ≡ n → Nat) → Step
test : Step → Nat → Nat
test s n with n
test (step f) n | zero = f n probe
test (step f) n | suc k = f k probe
module _ (a : Nat) where
  inner : Step → Nat → Nat
  inner s n with n
  inner (step f) n | zero = f n probe
  inner (step f) n | suc k = f k probe
|}
          head
      in
      accepts ~bare:true (source "_≡_");
      rejects ~bare:true (source "Nat") "wrong head");
  it "should resolve an earlier instance before reflecting a proof index"
    (fun () ->
      let source value =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType)

record Source : Set where
  field value : Nat
open Source {{...}} using (value)
instance
  source : Source
  source = record { value = %s }
data Proof : Nat → Set where
  ok : Proof zero
inspect : Term → Term → TC ⊤
inspect (def (quote Proof) (_ ∷ [])) h = unify h (con (quote ok) [])
inspect _ h = typeError (strErr "wrong head" ∷ [])
macro
  probe : Term → TC ⊤
  probe h = bindTC (inferType h) (λ ty → inspect ty h)
supply : (n : Nat) → Proof n → Nat
supply n p = n
test : Nat
test = supply value probe
|}
          value
      in
      accepts ~bare:true (source "zero");
      rejects ~bare:true (source "suc zero") "!=");
  it "should resolve a reflected instance before testing equality in catchTC"
    (fun () ->
      let source ?(outer = false) n =
        let start, finish =
          if outer then ("choose (", ") zero") else ("", "")
        in
        Metaprograms_sources_test.header
        ^ {|
record Key (A : Set) : Set where
  field read : A → ℕ
open Key {{...}}
instance
  key : Key ℕ
  key .read x = x
same : ∀ {A : Set} {{k : Key A}} (x : A) → read x ≡ 0 → ℕ
same x eq = 7
choose : ∀ {A : Set} {{k : Key A}} → ℕ → A → ℕ
choose x y = x + read y
test : ℕ
test = |}
        ^ start
        ^ {|unquote λ h →
  bindTC (checkType unknown unknown) λ p →
  bindTC (unify h (def (quote same) (vArg (lit (nat |}
        ^ n
        ^ {|)) ∷ vArg p ∷ []))) λ _ →
  catchTC (unify p (con (quote refl) [])) (typeError (strErr "different" ∷ []))|}
        ^ finish ^ {|
good : test ≡ 7
good = refl
|}
      in
      accepts (source "0");
      rejects (source "1") "different";
      (* The last argument of choose determines the earlier instance. *)
      accepts (source ~outer:true "0");
      rejects (source ~outer:true "1") "different");
  it "should run tactics as pinned Agda does" (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts ~bare:true
        {|
module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.List
open import Agda.Builtin.Nat
open import Agda.Builtin.Maybe
open import Agda.Builtin.Unit
open import Agda.Builtin.Reflection

vArg : {A : Set} → A → Arg A
vArg = arg (arg-info visible (modality relevant quantity-ω))

id : {A : Set} → A → A
id x = x

u1 : Nat
u1 = unquote (λ h → unify h (def (quote id) (vArg (lit (nat 1)) ∷ [])))
u1-ok : u1 ≡ 1
u1-ok = refl
u2 : Maybe Nat
u2 = unquote (λ h → unify h (con (quote just) (vArg (lit (nat 1)) ∷ [])))
u2-ok : u2 ≡ just 1
u2-ok = refl
u3 : Nat → Nat
u3 = unquote (λ h → unify h (lam visible (abs "x" (con (quote suc) (vArg (var 0 []) ∷ [])))))
u3-ok : u3 2 ≡ 3
u3-ok = refl
u4 : Set
u4 = unquote (λ h → unify h (pi (vArg (def (quote Nat) [])) (abs "_" (def (quote Nat) []))))
u4-ok : u4 ≡ (Nat → Nat)
u4-ok = refl
u5 : Nat
u5 = unquote (λ h → catchTC (bindTC (unify h (lit (nat 1))) (λ _ → typeError [])) (unify h (lit (nat 2))))
u5-ok : u5 ≡ 2
u5-ok = refl
u6 : Set₁
u6 = unquote (λ h → unify h (agda-sort (lit 0)))
u6-ok : u6 ≡ Set
u6-ok = refl
u7 : {A : Set} → A → A
u7 = unquote (λ h → unify h (lam visible (abs "x" (var 0 []))))
u8 : Nat
u8 = unquote (λ h → bindTC (returnTC 4) (λ n → unify h (lit (nat n))))
u8-ok : u8 ≡ 4
u8-ok = refl
|});
  let speculation =
    {|module test where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Sigma using (Σ; _,_)
open import Agda.Builtin.Reflection using
  (Term; TC; lit; nat; bindTC; returnTC; strErr; runSpeculative; catchTC; typeError;
   unify; inferType; freshName; unknown; checkType)

solve : Term → Nat → TC ⊤
solve h n = unify h (lit (nat n))

attempt : Term → Nat → Bool → TC (Σ Nat (λ _ → Bool))
attempt h n keep = bindTC (solve h n) λ _ → returnTC (n , keep)
|}
  in
  let probe body = speculation ^ "a : Nat\na = unquote λ h → " ^ body ^ "\n" in
  let proves body n =
    accepts ~bare:true
      (probe body ^ Printf.sprintf "value : a ≡ %d\nvalue = refl\n" n)
  in
  let refuses body reason = rejects ~bare:true (probe body) reason in
  it "should commit or discard a speculative action according to its flag"
    (fun () ->
      proves "bindTC (runSpeculative (attempt h 2 false)) λ _ → solve h 3" 3;
      proves "bindTC (runSpeculative (attempt h 4 true)) λ _ → returnTC tt" 4;
      proves "bindTC (runSpeculative (attempt h 5 false)) (solve h)" 5;
      refuses "bindTC (runSpeculative (attempt h 2 true)) λ _ → solve h 3"
        "2 != 3";
      refuses "bindTC (runSpeculative (attempt h 2 false)) λ _ → returnTC tt"
        "unsolved metavariable";
      refuses "bindTC (runSpeculative (returnTC (2 , 3))) (solve h)"
        "Nat !=< Bool";
      refuses
        {|bindTC (runSpeculative (bindTC (unify h (quoteTerm tt)) λ _ →
     returnTC (4 , false))) (solve h)|}
        "⊤ !=< Nat";
      refuses
        {|bindTC (runSpeculative (bindTC (attempt h 2 true) λ _ →
     typeError (strErr "rejected" ∷ []))) (solve h)|}
        "rejected");
  it "should undo nested commits with the enclosing trial" (fun () ->
      proves
        {|bindTC (runSpeculative (bindTC (runSpeculative (attempt h 5 true)) λ n →
     returnTC (n , false))) λ _ → solve h 7|}
        7;
      proves
        {|bindTC (runSpeculative (bindTC (runSpeculative (attempt h 1 false)) λ _ →
     attempt h 4 true)) λ _ → returnTC tt|}
        4;
      proves
        {|catchTC (bindTC (runSpeculative (attempt h 1 true)) λ _ → typeError [])
    (solve h 8)|}
        8;
      proves
        {|catchTC (bindTC (runSpeculative (bindTC (attempt h 1 true) λ _ →
     typeError [])) (solve h)) (solve h 8)|}
        8;
      proves
        {|bindTC (runSpeculative (catchTC (bindTC (attempt h 2 true) λ _ →
     typeError []) (attempt h 3 false))) λ _ → solve h 4|}
        4;
      proves
        {|bindTC (runSpeculative (bindTC (inferType h) λ _ →
     returnTC (6 , false))) (solve h)|}
        6);
  it "should refuse escaping state and unchecked speculative obligations"
    (fun () ->
      refuses
        "bindTC (runSpeculative (returnTC (h , false))) λ t → unify t (lit \
         (nat 8))"
        "a metavariable escaping runSpeculative";
      refuses
        "bindTC (runSpeculative (returnTC ((λ (x : Nat) → x) , false))) λ f → \
         solve h (f 9)"
        "a non-data result escaping runSpeculative";
      refuses
        {|bindTC (runSpeculative (bindTC (freshName "x") λ _ →
     returnTC (2 , false))) (solve h)|}
        "freshName inside catchTC or runSpeculative";
      refuses
        {|bindTC (runSpeculative (bindTC (checkType unknown unknown) λ _ →
     returnTC (2 , false))) (solve h)|}
        "runSpeculative with pending obligations");
  it "should charge nested speculation to the checking budget" (fun () ->
      let source count =
        speculation
        ^ Printf.sprintf
            {|nest : Nat → TC Nat
nest zero = returnTC zero
nest (suc n) = runSpeculative (bindTC (nest n) λ v → returnTC (v , false))

a : Nat
a = unquote λ h → bindTC (nest %d) (solve h)
ap : a ≡ zero
ap = refl
|}
            count
      in
      accepts ~bare:true (source 200);
      rejects ~bare:true (source 21000) "checking resource budget exhausted");
  it "should check the terms that a tactic unifies" (fun () ->
      rejects (run "unify h (lit (string \"three\"))") "!=<";
      rejects (run "unify h unknown") "unsolved";
      rejects (run "returnTC tt") "unsolved";
      rejects (run "unify h (var 0 [])") "a reflected variable is out of scope";
      rejects
        (run "unify h (def (quote zero) [])")
        "def applied to a constructor";
      rejects
        (run "unify h (con (quote ℕ) [])")
        "con applied to a name that is no constructor";
      rejects (run "unify (lit (nat 1)) (lit (nat 2))") "1 != 2")
