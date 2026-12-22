let accepts, rejects = Source_cases.(accepts, rejects)
let rewriting, relation = Rewriting_sources_test.(rewriting, relation)

let register it =
  it "should match a constructor under the binder of a function argument"
    (fun () ->
      let source goal =
        relation
        ^ {|
postulate
  f : (ℕ → ℕ) → ℕ
  f-suc : f suc ≡ 0
{-# REWRITE f-suc #-}
test : f |}
        ^ goal ^ {| ≡ 0
test = refl
|}
      in
      accepts ~options:rewriting (source "suc");
      accepts ~options:rewriting (source "(λ x → suc x)");
      rejects ~options:rewriting (source "(λ x → suc (suc x))") "!=<";
      rejects ~options:rewriting (source "(λ x → 1)") "!=<");
  it "should solve a variable applied to the locals of a pattern" (fun () ->
      let source right =
        relation
        ^ {|
postulate
  k : ℕ → ℕ
  g : (ℕ → ℕ) → ℕ
  g-suc : (h : ℕ → ℕ) → g (λ x → suc (h x)) ≡ h 0
{-# REWRITE g-suc #-}
test : (a b : ℕ) → g (λ x → suc (k (x + a) + k b)) ≡ |}
        ^ right ^ {|
test a b = refl
|}
      in
      accepts ~options:rewriting (source "k a + k b");
      rejects ~options:rewriting (source "k b + k a") "!=<");
  it "should keep the order of two locals" (fun () ->
      let source right =
        relation
        ^ {|
postulate
  k : ℕ → ℕ → ℕ
  p : (ℕ → ℕ → ℕ) → ℕ
  p-suc : (h : ℕ → ℕ → ℕ) → p (λ x y → suc (h y x)) ≡ h 3 4
{-# REWRITE p-suc #-}
test : p (λ x y → suc (k x y)) ≡ |}
        ^ right ^ {|
test = refl
|}
      in
      accepts ~options:rewriting (source "k 4 3");
      rejects ~options:rewriting (source "k 3 4") "!=<");
  it "should not let a local escape from a constant variable" (fun () ->
      let source body =
        relation
        ^ {|
postulate
  c : (ℕ → ℕ) → ℕ
  c-suc : (n : ℕ) → c (λ _ → suc n) ≡ n
{-# REWRITE c-suc #-}
test : (m : ℕ) → c (λ x → |}
        ^ body ^ {|) ≡ m
test m = refl
|}
      in
      accepts ~options:rewriting (source "suc m");
      rejects ~options:rewriting (source "suc x") "!=<");
  it "should try an older rule after a defined function fails to match"
    (fun () ->
      let source right =
        relation
        ^ {|
cons : ℕ → (ℕ → ℕ) → ℕ → ℕ
cons n f zero = n
cons n f (suc x) = f x
postulate
  s : (ℕ → ℕ) → ℕ
  split : (n : ℕ) (f : ℕ → ℕ) → s (cons n f) ≡ suc n
  s-suc : s suc ≡ 7
{-# REWRITE split #-}
{-# REWRITE s-suc #-}
first : s suc ≡ 7
first = refl
second : (f : ℕ → ℕ) → s (cons 4 f) ≡ |}
        ^ right ^ {|
second f = refl
|}
      in
      accepts ~options:rewriting (source "5");
      rejects ~options:rewriting (source "7") "!=<");
  it "should match an abstract function as a neutral head" (fun () ->
      let source right =
        relation
        ^ {|
abstract
  shift : (ℕ → ℕ) → ℕ → ℕ
  shift f x = suc (f x)
postulate
  s : (ℕ → ℕ) → ℕ
  s-shift : (f : ℕ → ℕ) → s (shift f) ≡ f 0
{-# REWRITE s-shift #-}
test : s (shift suc) ≡ |}
        ^ right ^ {|
test = refl
|}
      in
      accepts ~options:rewriting (source "1");
      rejects ~options:rewriting (source "2") "!=<");
  it "should reduce a split call by its clauses before its rules" (fun () ->
      let source right =
        relation
        ^ {|
data T : Set where
  leaf : ℕ → T
  op : ℕ → T
r r' : T → T
r (leaf x) = leaf x
r (op a) = op (suc a)
r' (leaf x) = leaf x
r' (op a) = op (suc (suc a))
postulate
  P : ℕ → Set
  r-r' : (t : T) → r t ≡ r' t
  step : (a : ℕ) → P a → P (|}
        ^ right
        ^ {|)
{-# REWRITE r-r' #-}
F : T → Set
F (leaf x) = ℕ
F (op a) = P a
go : (t : T) → F t → F (r t)
go (leaf x) q = q
go (op a) q = step a q
|}
      in
      accepts ~options:rewriting (source "suc a");
      rejects ~options:rewriting (source "suc (suc a)") "!=<");
  it "should wait for the argument of an abstract function with rules"
    (fun () ->
      let source right =
        relation
        ^ {|
postulate
  T : Set
  P : T → Set
  k seq : ℕ → ℕ → ℕ
  sub : ℕ → T → T
abstract
  s : ℕ → T → T
  s n x = sub n x
postulate
  fuse : (m n : ℕ) (x : T) → s n (s m x) ≡ s (seq m n) x
  weaken : {x : T} → P x → P (s 1 x)
{-# REWRITE fuse #-}
test : {x : T} {n : ℕ} → P (s n x) → P (s |}
        ^ right ^ {| x)
test p = weaken p
|}
      in
      accepts ~options:rewriting (source "(seq n 1)");
      rejects ~options:rewriting (source "(seq 1 n)") "!=<")
