let accepts, rejects = Source_cases.(accepts, rejects)

let rewriting, relation, fatal_rejects =
  Rewriting_sources_test.(rewriting, relation, fatal_rejects)

let register it =
  it "should try the next rule when a continuation awaits a mutual definition"
    (fun () ->
      let source result =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality.Rewrite
postulate
  Tag : Set
  tag : (ℕ → ℕ) → Tag
  ret : ℕ → ℕ
  run : (ℕ → ℕ) → Tag → ℕ → (ℕ → ℕ) → ℕ
  beta : (g : ℕ → ℕ) (t : Tag) (n : ℕ) (f : ℕ → ℕ) → run g t n f ≡ 0
  eta : (g : ℕ → ℕ) (n : ℕ) → run g (tag g) n ret ≡ 1
{-# REWRITE beta eta #-}
mutual
  later : ℕ → ℕ
  test : run (λ _ → 0) (tag (λ _ → 1)) 0 (λ x → later x) ≡ %d
  test = refl
  later x = ret x
|}
          result
      in
      accepts ~options:rewriting (source 0);
      rejects ~options:rewriting (source 1) "!=<");
  it "should leave a constructor in a Prop field proof irrelevant" (fun () ->
      rejects ~options:"{-# OPTIONS --prop --rewriting #-}\n"
        {|
open import Agda.Builtin.Equality.Rewrite
data P : Prop where
  proof : P
record R : Set where
  constructor mk
  field p : P
postulate
  ret : R → ℕ
  run : (R → ℕ) → ℕ
  other : (f : R → ℕ) → run f ≡ 0
  eta : run ret ≡ 1
{-# REWRITE other eta #-}
test : run (λ _ → ret (mk proof)) ≡ 0
test = refl
|}
        "!=<");
  it "should refute a continuation after an inconclusive repeated index"
    (fun () ->
      let source n =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality.Rewrite
Family : Set₁
Family = ℕ → Set
data Tree : Family where
  leaf : Tree 0
  next : Tree 0 → Tree 0
record Inner : Set where
  constructor one
  field key : Tree 0
record Outer : Set where
  constructor wrap
  field
    first : ℕ
    inner : Inner
postulate
  Tag : Set
  tag : (ℕ → ℕ) → Tag
  ret : Outer → ℕ
  run : (ℕ → ℕ) → Tag → ℕ → (Outer → ℕ) → ℕ
  beta : (g : ℕ → ℕ) (t : Tag) (n : ℕ) (f : Outer → ℕ) → run g t n f ≡ 0
  eta : (g : ℕ → ℕ) (n : ℕ) → run g (tag g) n ret ≡ 1
{-# REWRITE beta eta #-}
test : run (λ n → 0) (tag (λ n → 1)) 0
           (λ x → ret (wrap (Outer.first x) (one (next (Inner.key (Outer.inner x)))))) ≡ %d
test = refl
|}
          n
      in
      accepts ~options:rewriting (source 0);
      rejects ~options:rewriting (source 1) "!=<");
  it "should distinguish an updated relevant field in an eta expansion"
    (fun () ->
      let source relevance value expected =
        Printf.sprintf
          {|
open import Agda.Builtin.Equality.Rewrite
data Tree : Set where
  leaf : Tree
  next : Tree → Tree
record Inner : Set where
  constructor one
  field %skey : Tree
record Outer : Set where
  constructor wrap
  field inner : Inner
postulate
  ret : Outer → ℕ
  run : (Outer → ℕ) → ℕ
  beta : (f : Outer → ℕ) → run f ≡ 0
  eta : run ret ≡ 1
{-# REWRITE beta eta #-}
test : run (λ x → ret (wrap (one (%s)))) ≡ %d
test = refl
|}
          relevance value expected
      in
      let update = "next (Inner.key (Outer.inner x))" in
      accepts ~options:rewriting (source "" update 0);
      rejects ~options:rewriting (source "" update 1) "!=<";
      rejects ~options:rewriting (source "" "Inner.key (Outer.inner x)" 0) "!=<";
      rejects ~options:rewriting (source "." "next leaf" 0) "!=<");
  it "should register an abstract proof without exposing the function body"
    (fun () ->
      let source =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Equality.Rewrite
abstract
  f : Nat → Nat
  f n = n
abstract
  rule : ∀ n → f (suc n) ≡ suc n
  rule n = refl
{-# REWRITE rule #-}
test : ∀ n → f (suc n) ≡ suc n
test n = refl
run : (Nat → Nat) → Nat → Nat
run g x = g x
resumed : ∀ n → run f (suc n) ≡ suc n
resumed n = refl
|}
      in
      accepts ~bare:true ~options:rewriting source;
      rejects ~bare:true ~options:rewriting
        (source ^ "hidden : f zero ≡ zero\nhidden = refl\n")
        "!=<";
      rejects ~bare:true ~options:rewriting
        (source ^ "hidden : run f zero ≡ zero\nhidden = refl\n")
        "!=<");
  it "should reduce a fully applied linear constructor head" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ "data Bit : Set where\n\
         \  old fresh : Bit\n\
         \  wrap : Bit → Bit\n\
          saved : Bit\n\
          saved = old\n\
          postulate\n\
         \  update : old ≡ fresh\n\
         \  unwrap : (x : Bit) → wrap x ≡ x\n\
          {-# REWRITE update unwrap #-}\n\
          same : (x : Bit) → wrap x ≡ x\n\
          same x = refl\n\
          stored : wrap saved ≡ fresh\n\
          stored = refl\n"));
  it "should quote the reduct of a reflected nullary constructor" (fun () ->
      (* Agda 2.8.0 accepts the same file. *)
      accepts ~bare:true ~options:rewriting
        {|module test where
open import Agda.Builtin.Equality
open import Agda.Builtin.Equality.Rewrite
open import Agda.Builtin.List using ([])
open import Agda.Builtin.Reflection

data Bit : Set where
  old fresh : Bit
postulate update : old ≡ fresh
{-# REWRITE update #-}

result : Term
result = unquote λ h → bindTC (normalise (con (quote old) [])) λ t →
  bindTC (quoteTC t) (unify h)

witness : result ≡ con (quote fresh) []
witness = refl
|});
  it "should check parameters separately from constructor fields" (fun () ->
      let rule =
        relation
        ^ "data Box (A : Set) : Set where\n\
          \  raw cooked : A → Box A\n\
           postulate r : (A : Set) (x : A) → raw x ≡ cooked x\n\
           {-# REWRITE r #-}\n"
      in
      accepts ~options:rewriting rule;
      rejects ~options:rewriting
        (rule
       ^ "wrong : (A : Set) (x : A) → raw x ≡ cooked x\nwrong A x = refl\n")
        "!=<";
      let tagged = "data Tag (n : ℕ) : Set where\n  raw cooked : ℕ → Tag n\n" in
      fatal_rejects
        (tagged
       ^ "postulate specialized : raw {zero} zero ≡ cooked {zero} zero\n\
          {-# REWRITE specialized #-}\n")
        "[RewriteConstructorParametersNotGeneral]";
      fatal_rejects
        (tagged
       ^ "postulate repeated : (n : ℕ) → raw {n} n ≡ cooked {n} n\n\
          {-# REWRITE repeated #-}\n")
        "[RewriteVariablesBoundMoreThanOnce]";
      fatal_rejects
        (tagged
       ^ "postulate\n\
         \  compute : (n : ℕ) → Tag n\n\
         \  needed : (n x : ℕ) → raw {n} x ≡ compute n\n\
          {-# REWRITE needed #-}\n")
        "[RewriteVariablesNotBoundByLHS]");
  it "should validate natural constructor rules before fast reduction"
    (fun () ->
      let rule =
        relation
        ^ "postulate peel : (n : ℕ) → suc n ≡ n\n{-# REWRITE peel #-}\n"
      in
      accepts ~options:rewriting rule;
      rejects ~options:rewriting
        (rule ^ "wrong : (n : ℕ) → suc n ≡ n\nwrong n = refl\n")
        "!=<";
      fatal_rejects
        "postulate unbound : (n unused : ℕ) → suc n ≡ n\n\
         {-# REWRITE unbound #-}\n"
        "[RewriteVariablesNotBoundByLHS]";
      fatal_rejects
        "postulate at-zero : suc zero ≡ zero\n{-# REWRITE at-zero #-}\n"
        "[RewriteLHSNotDefinitionOrConstructor]");
  it "should make a postulate compute by its rules" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  double : ℕ → ℕ\n\
         \  double-z : double zero ≡ zero\n\
         \  double-s : (n : ℕ) → double (suc n) ≡ suc (suc (double n))\n\
          {-# REWRITE double-z double-s #-}\n\
          four : double 2 ≡ 4\n\
          four = refl\n");
      (* A rule of arity zero rewrites a type. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  A : Set\n\
         \  A-ℕ : A ≡ ℕ\n\
          {-# REWRITE A-ℕ #-}\n\
          a : A\n\
          a = zero\n");
      (* Extra arguments are applied to the right-hand side. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ → ℕ\n\
         \  g : ℕ → ℕ → ℕ\n\
         \  f-g : (n : ℕ) → f n ≡ g n\n\
          {-# REWRITE f-g #-}\n\
          same : (m n : ℕ) → f m n ≡ g m n\n\
          same m n = refl\n"));
  it "should rewrite a function where its clauses are stuck" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ "cong : {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y\n\
          cong f refl = refl\n\
          +zero : {m : ℕ} → m + zero ≡ m\n\
          +zero {zero} = refl\n\
          +zero {suc m} = cong suc +zero\n\
          +suc : {m n : ℕ} → m + suc n ≡ suc (m + n)\n\
          +suc {zero} = refl\n\
          +suc {suc m} = cong suc +suc\n\
          {-# REWRITE +zero +suc #-}\n\
          +comm : {m n : ℕ} → m + n ≡ n + m\n\
          +comm {zero} = refl\n\
          +comm {suc m} = cong suc (+comm {m = m})\n\
          literal : (m : ℕ) → m + 3 ≡ suc (suc (suc m))\n\
          literal m = refl\n");
      (* Without the rules the same proof fails. *)
      rejects "+right : (m : ℕ) → m + zero ≡ m\n+right m = refl\n" "!=<");
  it "should match literals, successors, and records with eta" (fun () ->
      let source =
        relation
        ^ "postulate\n\
          \  f : ℕ → ℕ\n\
          \  f-2 : f 2 ≡ 0\n\
          \  f-s : (n : ℕ) → f (suc (suc (suc n))) ≡ n\n\
           {-# REWRITE f-2 f-s #-}\n\
           two : f (suc (suc zero)) ≡ 0\n\
           two = refl\n\
           five : f 5 ≡ 2\n\
           five = refl\n\
           opened : (n : ℕ) → f (suc (suc (suc n))) ≡ n\n\
           opened n = refl\n\
           record P : Set where\n\
          \  constructor _,_\n\
          \  field\n\
          \    fst snd : ℕ\n\
           postulate\n\
          \  h : P → ℕ\n\
          \  h-pair : (m n : ℕ) → h (m , n) ≡ m + n\n\
           {-# REWRITE h-pair #-}\n\
           eta : (p : P) → h p ≡ P.fst p + P.snd p\n\
           eta p = refl\n"
      in
      accepts ~options:rewriting source;
      rejects ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ\n\
         \  f-2 : f 2 ≡ 0\n\
          {-# REWRITE f-2 #-}\n\
          three : f 3 ≡ 0\n\
          three = refl\n")
        "!=<";
      rejects ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ\n\
         \  f-2 : f 2 ≡ 0\n\
          {-# REWRITE f-2 #-}\n\
          other : (n : ℕ) → f (suc n) ≡ 0\n\
          other n = refl\n")
        "!=<");
  it "should match text literals and wait for missing arguments" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ "open import Agda.Builtin.String\n\
          postulate\n\
         \  s : String → ℕ\n\
         \  s-a : s \"a\" ≡ 1\n\
          {-# REWRITE s-a #-}\n\
          a : s \"a\" ≡ 1\n\
          a = refl\n\
          g : String → ℕ\n\
          g = s\n\
          via : g \"a\" ≡ 1\n\
          via = refl\n");
      rejects ~options:rewriting
        (relation
       ^ "open import Agda.Builtin.String\n\
          postulate\n\
         \  s : String → ℕ\n\
         \  s-a : s \"a\" ≡ 1\n\
          {-# REWRITE s-a #-}\n\
          b : s \"b\" ≡ 1\n\
          b = refl\n")
        "!=<");
  it "should try the newest rule first" (fun () ->
      let rules order =
        "postulate\n\
        \  f : ℕ → ℕ\n\
        \  f-0 : f zero ≡ 0\n\
        \  f-1 : (n : ℕ) → f n ≡ 1\n\
         {-# REWRITE " ^ order ^ " #-}\n"
      in
      accepts ~options:rewriting
        (relation ^ rules "f-0 f-1" ^ "one : f zero ≡ 1\none = refl\n");
      (* Agda checks every rule of a pragma before adding any, so f-1 does
         not rewrite the left-hand side of f-0, which is tried first. *)
      accepts ~options:rewriting
        (relation ^ rules "f-1 f-0" ^ "zero' : f zero ≡ 0\nzero' = refl\n");
      accepts ~options:rewriting
        (relation
        ^ rules "f-0 #-}\n{-# REWRITE f-1"
        ^ "one : f zero ≡ 1\none = refl\n");
      rejects ~options:rewriting
        (relation ^ rules "f-1 f-0" ^ "one : f zero ≡ 1\none = refl\n")
        "!=<";
      (* A rule of an earlier pragma does rewrite it. *)
      fatal_rejects
        (rules "f-1 #-}\n{-# REWRITE f-0")
        "[RewriteLHSReduces] f-0 is not a legal rewrite rule, since the \
         left-hand side f zero reduces to 1");
  it "should compare the occurrences of a repeated variable" (fun () ->
      let rules =
        relation
        ^ "postulate\n\
          \  f : ℕ → ℕ → ℕ\n\
          \  f-any : (x y : ℕ) → f x y ≡ 1\n\
          \  f-diag : (x : ℕ) → f x x ≡ 0\n\
          \  q : ℕ\n\
          \  j : ℕ → ℕ\n\
           {-# REWRITE f-any f-diag #-}\n"
      in
      (* Each equation is checked against pinned Agda 2.8.0: equal
         literals, a literal and successors, equal successors; then
         distinct literals, constructors, variables, and a postulate, which
         fall through to f-any. *)
      accepts ~options:rewriting
        (rules
       ^ "a : f 2 2 ≡ 0\n\
          a = refl\n\
          c : f 2 (suc (suc zero)) ≡ 0\n\
          c = refl\n\
          d : (n : ℕ) → f (suc n) (suc n) ≡ 0\n\
          d n = refl\n\
          b : f 2 3 ≡ 1\n\
          b = refl\n\
          e : (n : ℕ) → f zero (suc n) ≡ 1\n\
          e n = refl\n\
          g : (n m : ℕ) → f n m ≡ 1\n\
          g n m = refl\n\
          h : (n : ℕ) → f n q ≡ 1\n\
          h n = refl\n\
          l : (n : ℕ) → f 3 n ≡ 1\n\
          l n = refl\n\
          m : (n : ℕ) → f (suc n) 3 ≡ 1\n\
          m n = refl\n\
          s : (n : ℕ) → f (j n) (j n) ≡ 0\n\
          s n = refl\n");
      (* Agda tells j n from j m by the domain of j and rewrites by f-any;
         agx leaves the application stuck. *)
      rejects ~options:rewriting
        (rules ^ "t : (n m : ℕ) → f (j n) (j m) ≡ 1\nt n m = refl\n")
        "!=<";
      (* A comparison that waits for a metavariable fires once it is
         solved. Without f-any, which would apply at once. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ → ℕ\n\
         \  f-diag : (x : ℕ) → f x x ≡ 0\n\
          {-# REWRITE f-diag #-}\n\
          both : {n : ℕ} → f n 2 ≡ 0 → n ≡ 2 → ℕ\n\
          both _ _ = 0\n\
          use : ℕ\n\
          use = both refl refl\n");
      let records =
        relation
        ^ "record P : Set where\n\
          \  constructor _,_\n\
          \  field\n\
          \    fst snd : ℕ\n\
           postulate\n\
          \  A : Set\n\
          \  a b : A\n\
          \  pf : P → P → ℕ\n\
          \  pf-any : (x y : P) → pf x y ≡ 1\n\
          \  pf-diag : (x : P) → pf x x ≡ 0\n\
          \  af : A → A → ℕ\n\
          \  af-any : (x y : A) → af x y ≡ 1\n\
          \  af-diag : (x : A) → af x x ≡ 0\n\
           {-# REWRITE pf-any pf-diag af-any af-diag #-}\n"
      in
      (* A record with eta is compared with its projections. *)
      accepts ~options:rewriting
        (records
       ^ "u : (p : P) → pf p (P.fst p , P.snd p) ≡ 0\n\
          u p = refl\n\
          v : (p : P) → pf (P.fst p , P.snd p) p ≡ 0\n\
          v p = refl\n\
          x : af a a ≡ 0\n\
          x = refl\n");
      (* A bare postulated carrier has no eta. Distinct record variables
         and a field compared with a projection still stay undecided. *)
      accepts ~options:rewriting (records ^ "y : af a b ≡ 1\ny = refl\n");
      rejects ~options:rewriting
        (records ^ "w : (p q : P) → pf p q ≡ 1\nw p q = refl\n")
        "!=<";
      rejects ~options:rewriting (records ^ "y : af a b ≡ 0\ny = refl\n") "!=<";
      rejects ~options:rewriting
        (records ^ "z : (p : P) → pf p (P.fst p , 0) ≡ 1\nz p = refl\n")
        "!=<";
      (* Distinct constructors, successors of distinct variables, a
         postulate applied to distinct literals, fields of record values, an
         irrelevant field, and a variable whose type is a variable. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ → ℕ\n\
         \  f-any : (x y : ℕ) → f x y ≡ 1\n\
         \  f-diag : (x : ℕ) → f x x ≡ 0\n\
         \  j : ℕ → ℕ\n\
         \  bf : Bool → Bool → ℕ\n\
         \  bf-any : (x y : Bool) → bf x y ≡ 1\n\
         \  bf-diag : (x : Bool) → bf x x ≡ 0\n\
         \  q : (A : Set) → A → A → ℕ\n\
         \  q-diag : (A : Set) (x : A) → q A x x ≡ 0\n\
          {-# REWRITE f-any f-diag bf-any bf-diag q-diag #-}\n\
          a1 : bf true false ≡ 1\n\
          a1 = refl\n\
          a2 : bf true true ≡ 0\n\
          a2 = refl\n\
          a3 : (n m : ℕ) → f (suc n) (suc m) ≡ 1\n\
          a3 n m = refl\n\
          a4 : f (j 2) (j 3) ≡ 1\n\
          a4 = refl\n\
          a5 : q ℕ 2 2 ≡ 0\n\
          a5 = refl\n\
          record P : Set where\n\
         \  constructor _,_\n\
         \  field\n\
         \    fst snd : ℕ\n\
          record R : Set where\n\
         \  constructor r\n\
         \  field\n\
         \    n : ℕ\n\
         \    .e : n ≡ n\n\
          postulate\n\
         \  pf : P → P → ℕ\n\
         \  pf-any : (x y : P) → pf x y ≡ 1\n\
         \  pf-diag : (x : P) → pf x x ≡ 0\n\
         \  rf : R → R → ℕ\n\
         \  rf-diag : (x : R) → rf x x ≡ 0\n\
          {-# REWRITE pf-any pf-diag rf-diag #-}\n\
          a6 : pf (1 , 2) (1 , 3) ≡ 1\n\
          a6 = refl\n\
          a7 : (x : R) → rf x (r (R.n x) refl) ≡ 0\n\
          a7 x = refl\n\
          a8 : (p : P) → f (P.fst p) (P.snd p) ≡ 1\n\
          a8 p = refl\n\
          a9 : (p : P) → f (P.fst p) (P.fst p) ≡ 0\n\
          a9 p = refl\n");
      (* At a type that is a variable, j 2 and j 3 could be equal by eta, so
         agx does not try q-any, which Agda applies. *)
      rejects ~options:rewriting
        (relation
       ^ "postulate\n\
         \  j : ℕ → ℕ\n\
         \  q : (A : Set) → A → A → ℕ\n\
         \  q-any : (A : Set) (x y : A) → q A x y ≡ 1\n\
         \  q-diag : (A : Set) (x : A) → q A x x ≡ 0\n\
          {-# REWRITE q-any q-diag #-}\n\
          c : q ℕ (j 2) (j 3) ≡ 1\n\
          c = refl\n")
        "!=<";
      (* Comparisons below a postulate and against a function stuck on a
         metavariable wait for it. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ → ℕ\n\
         \  f-diag : (x : ℕ) → f x x ≡ 0\n\
         \  j : ℕ → ℕ\n\
          {-# REWRITE f-diag #-}\n\
          g : ℕ → ℕ\n\
          g zero = zero\n\
          g (suc n) = n\n\
          b0 : {n : ℕ} → f (j n) (j 2) ≡ 0 → n ≡ 2 → ℕ\n\
          b0 _ _ = 0\n\
          u0 : ℕ\n\
          u0 = b0 refl refl\n\
          b1 : {n : ℕ} → f (g n) 0 ≡ 0 → n ≡ 0 → ℕ\n\
          b1 _ _ = 0\n\
          u1 : ℕ\n\
          u1 = b1 refl refl\n\
          b2 : {n : ℕ} → f 0 (g n) ≡ 0 → n ≡ 0 → ℕ\n\
          b2 _ _ = 0\n\
          u2 : ℕ\n\
          u2 = b2 refl refl\n"));
  it "should leave out a rule whose head returns other arguments" (fun () ->
      let rules =
        "g : ℕ → ℕ → ℕ\n\
         g zero y = y\n\
         g (suc x) y = suc (g x y)\n\
         postulate r : (x : ℕ) → g zero (g x zero) ≡ x\n\
         {-# REWRITE r #-}\n"
      in
      (* The clause [g zero y = y] turns the left-hand side into [g x zero],
         an application of the same head to other arguments. *)
      fatal_rejects rules
        "[RewriteLHSReduces] r is not a legal rewrite rule, since the \
         left-hand side g zero (g x zero) reduces to g x 0";
      rejects ~options:rewriting
        (relation ^ rules ^ "t : (a : ℕ) → g a zero ≡ a\nt a = refl\n")
        "!=<";
      (* Arguments that only compute are convertible with the written
         ones, so the rule matches their values. *)
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ → ℕ\n\
         \  r : (x : ℕ) → f (0 + 0) x ≡ x\n\
          {-# REWRITE r #-}\n\
          t : (a : ℕ) → f zero a ≡ a\n\
          t a = refl\n"));
  it "should stop a rule that applies its own head as a resource error"
    (fun () ->
      (* Agda accepts this module, since nothing forces [h zero]; agx
         evaluates the argument of [suc] and runs out of depth instead of
         stack. *)
      rejects ~options:rewriting
        (relation
       ^ "postulate\n\
         \  h : ℕ → ℕ\n\
         \  c : ℕ\n\
         \  r : (p : ℕ) → h p ≡ h (h zero)\n\
          {-# REWRITE r #-}\n\
          postulate s : c ≡ suc (h zero)\n")
        "budget exhausted";
      rejects ~options:rewriting
        (relation
       ^ "data Tag : Set where\n\
         \  here there : Tag\n\
          postulate self : here ≡ here\n\
          {-# REWRITE self #-}\n\
          blocked : there ≡ here\n\
          blocked = refl\n")
        "budget exhausted");
  it "should fire a rule once a metavariable it waits for is solved" (fun () ->
      accepts ~options:rewriting
        (relation
       ^ "postulate\n\
         \  f : ℕ → ℕ\n\
         \  f-0 : f zero ≡ 1\n\
          {-# REWRITE f-0 #-}\n\
          both : {n : ℕ} → f n ≡ 1 → n ≡ zero → ℕ\n\
          both _ _ = 0\n\
          use : ℕ\n\
          use = both refl refl\n"));
  it "should see only the rules of imported modules" (fun () ->
      let rules =
        "{-# OPTIONS --rewriting #-}\n\
         module Rules where\n\
         open import Agda.Builtin.Nat\n\
         open import Agda.Builtin.Equality\n\
         open import Agda.Builtin.Equality.Rewrite\n\
         postulate\n\
        \  A : Set\n\
         private postulate A-Nat : A ≡ Nat\n\
         {-# REWRITE A-Nat #-}\n"
      in
      let middle =
        "{-# OPTIONS --rewriting #-}\nmodule Middle where\nimport Rules\n"
      in
      let modules = [ ("Rules", rules); ("Middle", middle) ] in
      accepts ~options:rewriting ~modules
        "import Middle\nopen import Rules using (A)\na : A\na = 0\n";
      (* A module checked after the rules, without importing them, cannot
         use them, though the session has them. *)
      let head =
        "module Head where\n\
         open import Agda.Builtin.Nat\n\
         postulate f : Nat → Nat\n"
      and rule =
        "{-# OPTIONS --rewriting #-}\n\
         module Rule where\n\
         open import Agda.Builtin.Equality\n\
         open import Agda.Builtin.Equality.Rewrite\n\
         open import Head\n\
         postulate f-0 : f 0 ≡ 0\n\
         {-# REWRITE f-0 #-}\n"
      and late =
        "{-# OPTIONS --rewriting #-}\n\
         module Late where\n\
         open import Agda.Builtin.Equality\n\
         open import Head\n\
         test : f 0 ≡ 0\n\
         test = refl\n"
      in
      let modules = [ ("Head", head); ("Rule", rule); ("Late", late) ] in
      accepts ~options:rewriting ~modules
        "import Rule\nopen import Head\ntest : f 0 ≡ 0\ntest = refl\n";
      rejects ~options:rewriting ~modules "import Rule\nimport Late\n" "!=<";
      rejects ~modules:[ ("Rules", rules) ] "import Rules\n" "[InfectiveImport]")
