let accepts, rejects = Source_cases.(accepts, rejects)
let pair = Copatterns_sources_test.pair

let register it =
  it "should retain checked family arguments in dependent pair fields"
    (fun () ->
      let source depth tag item =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Equality using (_≡_; refl)

data Tree : Set where
  leaf : Nat → Tree
  fork : Tree → Tree → Tree
grow : Nat → Nat → Tree
grow zero n = leaf n
grow (suc k) n = fork (grow k n) (grow k (suc n))

data Wrap (n : Nat) (P : Nat → Set) : Set where
  box : Wrap n P
F : Nat → Set
F n = Wrap n (λ k → grow %d n ≡ grow %d k)

record Outer (P : Nat → Set) : Set where
  field
    tag : Nat
    item : P tag
open Outer
sample : (x : Nat) → F x → Outer F
tag (sample x p) = %s
item (sample x p) = %s
|}
          depth depth tag item
      in
      List.iter
        (fun eval_mode ->
          let check max_steps depth tag item =
            Check.run ~eval_mode ~max_steps ~path:"Demo.agda"
              (Source.of_string (source depth tag item))
          in
          Test.require
            (Result.is_ok (check 25_000 10 "x" "p"))
            "expanded the family when checking the second field";
          Test.assert_eq ~expected:Check.Resource
            (Result.get_error (check 200 10 "x" "p")).kind;
          List.iter
            (fun (tag, item) ->
              Test.assert_eq ~expected:Check.Typing
                (Result.get_error (check 25_000 2 tag item)).kind)
            [ ("suc x", "p"); ("x", "_") ])
        [ Term.Reference; Term.Cached; Term.Native; Term.Projection ];
      rejects ~bare:true (source 2 "x" "other") "not in scope");
  it "should align positional implicit variables in mixed field clauses"
    (fun () ->
      let options = Copatterns_sources_test.safe in
      let source value =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)
Pair = Σ Nat (λ _ → Nat)
f : {x y : Nat} → Nat → Pair
fst (f zero) = zero
snd (f {x} {y} zero) = %s
f (suc n) = n , n

law : (x y : Nat) → snd (f {x} {y} zero) ≡ x
law x y = refl
|}
          value
      in
      accepts ~bare:true ~options (source "x");
      rejects ~bare:true ~options (source "y") "!=<");
  it "should ignore only captures unused by all fields of a lazy record"
    (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source value target =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
record D : Set where
  no-eta-equality
  field
    object : Nat
    arrow : Nat → Nat
    law : arrow object ≡ object
open D
diag : Nat → Nat → D
object (diag t x) = %s
arrow (diag t x) y = y
law (diag t x) i = %s
test : (x : Nat) → diag 0 x ≡ diag 1 %s
test x i = diag 0 x
|}
          value value target
      in
      accepts ~options ~bare:true (source "x" "x");
      let reject value target =
        rejects ~options ~bare:true (source value target) "at the endpoint i1"
      in
      reject "t" "x";
      reject "x" "1");
  it "should project a sibling from a field's local definition" (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source first field =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Nat
open import Agda.Builtin.Cubical.Path
record R : Set where
  constructor make
  field
    x : Nat
    y : Nat
open R
pair : Nat → R
x (pair n) = %s
y (pair n) = read
  where
  read : Nat
  read = %s (pair n)
|}
          first field
      in
      let test =
        {|byPattern : R → Nat
byPattern (make a b) = b
test : (n : Nat) → byPattern (pair n) ≡ n
test n i = n
|}
      in
      accepts ~options ~bare:true (source "n" "x" ^ test);
      rejects ~options ~bare:true
        (source "suc n" "x" ^ test)
        "at the endpoint i0";
      rejects ~options ~bare:true (source "n" "y") "termination checking failed");
  it "should ignore a capture forwarded through both recursive fields"
    (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source first second =
        Printf.sprintf
          {|module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
outer : Bool → Nat → Bool
outer b n = fst (cup n)
  where
  cup : Nat → Σ Bool (λ _ → Bool)
  fst (cup zero) = %s
  fst (cup (suc k)) = fst (cup k)
  snd (cup zero) = %s
  snd (cup (suc k)) = snd (cup k)
test : (n : Nat) → outer true n ≡ outer false n
test n _ = outer true n
|}
          first second
      in
      accepts ~options ~bare:true (source "true" "false");
      let reject source =
        rejects ~options ~bare:true source "at the endpoint i1"
      in
      reject (source "b" "false");
      reject (source "true" "b"));
  it "should follow a recursive field in its sibling's path type" (fun () ->
      let options = "{-# OPTIONS --cubical --lossy-unification #-}\n" in
      let source value =
        {|module Demo where
open import Agda.Builtin.Bool
open import Agda.Builtin.Nat
open import Agda.Builtin.Sigma
open import Agda.Builtin.Cubical.Path
outer : Bool → Nat → Bool
outer b n = fst (cup n) true
  where
  cup : Nat → Σ (Bool → Bool) (λ f → f false ≡ false)
  fst (cup zero) true = |}
        ^ value
        ^ {|
  fst (cup zero) false = false
  fst (cup (suc k)) x = fst (cup k) x
  snd (cup zero) i = false
  snd (cup (suc k)) i = snd (cup k) i
test : (n : Nat) → outer true n ≡ outer false n
test n _ = outer true n
|}
      in
      accepts ~options ~bare:true (source "true");
      rejects ~options ~bare:true (source "b") "at the endpoint i1");
  it "should keep both endpoints when inferring a copattern path" (fun () ->
      let source premise proof =
        Printf.sprintf
          {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Sigma
open import Agda.Builtin.Nat
refl : {A : Set} {x : A} → x ≡ x
refl {x = x} _ = x
module _ {A : Set} (b : A) (F : A → b ≡ b) (d : (a : A) → F a ≡ refl) where
  pt : Σ (A → A) (λ g → g b ≡ b)
  pt = (λ _ → b) , refl
  f : Nat → A → pt ≡ pt
  fst (f m a i) x = F a i
  snd (f zero a i) j = d a j i
  snd (f (suc m) a i) j = d a j i
  postulate
    square : {a : Σ (A → A) (λ g → g b ≡ b)} {p q r s : a ≡ a}
      → %s → PathP (λ i → p i ≡ q i) r s
  test : (m : Nat) (g : A) → PathP (λ i → f m g i ≡ f m b i) refl refl
  test m g = square %s
|}
          premise proof
      in
      List.iter
        (fun options ->
          accepts ~bare:true ~options (source "r ≡ r" "refl");
          rejects ~bare:true ~options (source "p ≡ q" "refl") "!=";
          rejects ~bare:true ~options (source "r ≡ r" "_")
            "unsolved metavariable")
        [
          "{-# OPTIONS --cubical #-}\n";
          "{-# OPTIONS --cubical --lossy-unification #-}\n";
        ]);
  it "should check forced arguments in repeated with-clause heads" (fun () ->
      let options = "{-# OPTIONS --safe -Werror #-}\n" in
      let source forced =
        {|open import Agda.Builtin.Nat using (Nat; zero; suc)
data View : Nat → Set where
  z : View zero
  s : (n : Nat) → View (suc n)
view : (n : Nat) → View n
view zero = z
view (suc n) = s n
pick : Nat → Nat → Nat
pick x y with view x | view y
pick |}
        ^ forced
        ^ {| y | z | _ = y
pick .(suc x) .zero | s x | z = x
pick .(suc x) .(suc y) | s x | s y = y
|}
      in
      accepts ~bare:true ~options (source ".zero");
      rejects ~bare:true ~options (source ".(suc y)") "forced to be 0");
  it "should inherit projection syntax at an ellipsis under fatal warnings"
    (fun () ->
      let header =
        {|
{-# OPTIONS -Werror #-}
record R : Set₂ where
  field f : Set₁
|}
      in
      let parent = "test : R\ntest .R.f with R" in
      let check body = accepts ~bare:true (header ^ body) in
      let reject body = rejects ~bare:true (header ^ body) in
      let inherited = parent ^ "\n... | _ = Set\n" in
      check inherited;
      check (parent ^ " | R\n... | _ | {- trivia -} _ = Set\n");
      check
        "record S : Set where\n\
        \  test : R\n\
        \  test .R.f with R\n\
        \  ... | _ = Set\n";
      reject (parent ^ "\n... | _ = Set₁\n") "Set₂ !=< Set₁";
      let mismatch = "WithClauseProjectionFixityMismatch" in
      reject (parent ^ "\nR.f test | _ = Set\n") mismatch;
      reject "test : R\nR.f test with R\ntest .R.f | _ = Set\n" mismatch;
      reject
        (inherited ^ "other : R\nother .R.f with R\nR.f other | _ = Set\n")
        mismatch);
  let sigma =
    {|
record Σ (A : Set) (B : A → Set) : Set where
  constructor _,_
  field
    π₁ : A
    π₂ : B π₁
open Σ
T : Bool → Set
T true = ℕ
T false = Bool
|}
  in

  let irrelevant =
    {|
record Irr (A : Set) : Set where
  constructor [_]
  field .irr : A
open Irr
|}
  in

  it "should check only an erased field at compile time" (fun () ->
      let options = "{-# OPTIONS --safe --erasure #-}\n" in
      let source ?(after = "") ?(reverse = false) ghost live =
        let hidden = "copy n r .ghost = " ^ ghost ^ "\n" in
        let visible = "copy n r .live = " ^ live ^ "\n" in
        {|
open import Agda.Builtin.Nat using (Nat)
record Pair : Set where
  constructor pair
  field
    @0 ghost : Nat
    live : Nat
open Pair using (ghost; live)
copy : (@0 n : Nat) (r : Pair) → Pair
|}
        ^ (if reverse then visible ^ hidden else hidden ^ visible)
        ^ after
      in
      let accept = accepts ~options ~bare:true in
      let reject = rejects ~options ~bare:true in
      accept (source "r .ghost" "r .live");
      accept (source ~reverse:true "r .ghost" "r .live");
      accept (source "n" "r .live");
      reject (source "r .ghost" "r .ghost") "[DefinitionIsErased]";
      reject (source "r .ghost" "n") "[VariableIsErased]";
      reject
        (source ~after:"leak : Pair → Nat\nleak r = r .ghost\n" "r .ghost"
           "r .live")
        "[DefinitionIsErased]";
      reject
        (source "n module Inner where\n  hidden : Nat\n  hidden = r .ghost"
           "Inner.hidden n r")
        "[DefinitionIsErased]";
      reject (source "_" "r .live") "unsolved metavariable";
      reject (source "Pair" "r .live") "Set !=< Nat");
  it "should ensure that projections nest and take further arguments" (fun () ->
      accepts
        (pair
       ^ {|
nest : ℕ → (ℕ × Bool) × ℕ
fst (fst (nest n)) = n
snd (fst (nest n)) = false
snd (nest n) = n + n
a : nest 2 ≡ ((2 , false) , 4)
a = refl
later : ℕ → (ℕ × Bool) × ℕ
later n .fst .fst = n
later n .fst .snd = false
later n .snd = n + n
b : ∀ n → nest n ≡ later n
b n = refl
function : ℕ → (ℕ → ℕ) × Bool
fst (function n) m = n + m
snd (function n) = true
c : fst (function 2) 3 ≡ 5
c = refl
|}
        ));
  it "should keep hidden patterns on the field side of a projection" (fun () ->
      accepts
        {|record Smash (A : Set) : Set where
  field smash : {x y : A} → x ≡ y
open Smash {{...}}
instance
  law : {A : Set} {a b : A} → Smash (a ≡ b)
  smash {{law}} {x = refl} {refl} = refl
|};
      let prefix =
        {|record R : Set where
  field pick : {x : ℕ} → ℕ
open R
r : {x : ℕ} → R
|}
      in
      let result n =
        prefix ^ "pick r {x = n} = n\nproof : pick (r {1}) {2} ≡ " ^ n
        ^ "\nproof = refl\n"
      in
      accepts (result "2");
      rejects (result "1") "!=<";
      rejects (prefix ^ "pick r {n} {m} = n\n") "too many arguments";
      rejects
        {|record R : Set where
  field pick : {y : ℕ} → ℕ
open R
r : {x : ℕ} → R
pick r {x = n} = n
|}
        "unexpected hidden argument pattern");
  it "should align labelled arguments before the hidden field patterns"
    (fun () ->
      let prefix =
        {|record R : Set where
  field pick : {n : ℕ} → ℕ
open R
r : {a x : ℕ} → {{b : Bool}} → {n : ℕ} → R
|}
      in
      let clause patterns = prefix ^ "pick (r " ^ patterns ^ ") {n} = n\n" in
      let result patterns expected =
        clause patterns ^ "proof : pick (r {1} {2} {{true}} {3}) {4} ≡ "
        ^ expected ^ "\nproof = refl\n"
      in
      accepts (result "{x = x}" "4");
      accepts (result "{{b = b}}" "4");
      rejects (result "{x = x}" "3") "!=<";
      List.iter
        (fun patterns ->
          rejects (clause patterns)
            "unexpected hidden argument pattern before projection")
        [ "{x = x} {b = b}"; "{n = x} {n = y}"; "{{b = b}} {x = x}" ]);
  it "should ensure that hidden arguments stay in place" (fun () ->
      accepts
        (pair
       ^ {|
r : {A : Set} → ℕ → {B : Set} → ℕ × Bool
fst (r n) = n
snd (r {A} n {B}) = true
a : fst (r {ℕ} 4 {Bool}) ≡ 4
a = refl
|}
        );
      rejects
        (pair ^ "r : ℕ → ℕ → ℕ × Bool\nfst (r n) = n\nsnd (r n m) = true\n")
        "the projection fst applies to r after its 2 explicit arguments, but 1 \
         are matched here");
  it "should ensure that a later field sees the fields given before it"
    (fun () ->
      accepts
        (sigma ^ "dep : Bool → Σ Bool T\nπ₁ (dep b) = true\nπ₂ (dep b) = 5\n");
      (* A field is known to the clauses that follow all of its own. *)
      rejects
        (sigma ^ "dep : Bool → Σ Bool T\nπ₂ (dep b) = 5\nπ₁ (dep b) = true\n")
        "unsolved constraint";
      rejects
        (sigma
       ^ {|
dep : Bool → Σ Bool T
π₁ (dep true) = true
π₂ (dep false) = 5
π₁ (dep false) = true
π₂ (dep true) = 5
|}
        )
        "unsolved constraint");
  it "should ensure that every field must be defined and belong to the result"
    (fun () ->
      rejects
        (pair ^ "p : ℕ → ℕ × Bool\nfst (p n) = suc n\n")
        "incomplete pattern matching: no clause defines the field snd of p";
      rejects
        (pair ^ "p : ℕ → ℕ\nfst (p n) = suc n\n")
        "p cannot be defined by projections: its result type Nat is not a \
         record type";
      rejects
        (pair ^ sigma ^ "p : ℕ → ℕ × Bool\nπ₁ (p n) = true\nsnd (p n) = true\n")
        "π₁ is not a field of the record type Nat × Bool";
      rejects (pair ^ "fst (p n) = 1\n") "missing type signature for p");
  it "should compute a nested sibling without re-entering its caller" (fun () ->
      let fields =
        pair
        ^ {|
value : ℕ → ℕ × (ℕ × ℕ)
value n .fst = n
value n .snd .fst = suc n
value n .snd .snd = |}
      in
      let sibling = fields ^ "value n .snd .fst\n" in
      accepts (sibling ^ "ok : value 2 ≡ (2 , (3 , 3))\nok = refl\n");
      rejects (sibling ^ "bad : value 2 ≡ (2 , (3 , 2))\nbad = refl\n") "!=<";
      rejects (fields ^ "value n .snd .snd\n") "termination checking failed");
  it "should restore relevance before checking a sibling projection" (fun () ->
      let fields visible copy =
        {|
record View : Set where
  field
    .hidden : ℕ
    visible : ℕ
    copy : ℕ
open View
build : .ℕ → ℕ → View
build secret n .hidden = secret
build secret n .visible = |}
        ^ visible ^ "\nbuild secret n .copy = " ^ copy ^ "\n"
      in
      let project = "build secret n .visible" in
      let sibling = fields "suc n" project in
      accepts (sibling ^ "ok : build 10 2 .copy ≡ 3\nok = refl\n");
      rejects (sibling ^ "bad : build 10 2 .copy ≡ 10\nbad = refl\n") "!=<";
      rejects (fields "secret" project) "secret is irrelevant";
      rejects (fields "suc n" "secret") "secret is irrelevant");
  it "should distinguish calls to different fields of a path" (fun () ->
      let options = "{-# OPTIONS --cubical #-}\n" in
      let path first second =
        pair
        ^ {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path renaming (_≡_ to _≡p_)
p : (zero , zero) ≡p (zero , zero)
p i .fst = |}
        ^ first ^ "\np i .snd = " ^ second ^ "\n"
      in
      accepts ~options
        (path "zero" "p i .fst"
       ^ {|
test : (i : I) → p i .snd ≡p zero
test i j = zero
r : (zero , zero) ≡p (zero , zero)
r i .fst = zero
r i .snd = zero
eq : (i : I) → p i ≡p r i
eq i j = p i
|}
        );
      rejects ~options (path "zero" "p i .snd") "termination checking failed";
      rejects ~options
        (path "p i .snd" "p i .fst")
        "termination checking failed");
  it "should ensure that recursion through a field must decrease" (fun () ->
      rejects
        (pair ^ "p : ℕ → ℕ × Bool\nfst (p n) = fst (p n)\nsnd (p n) = true\n")
        "termination checking failed";
      rejects
        (pair ^ "p : ℕ → ℕ × Bool\nfst (p n) = 0\nsnd (p n) = snd (p (suc n))\n")
        "termination checking failed");
  it
    "should ensure that an irrelevant field may take irrelevant arguments apart"
    (fun () ->
      accepts
        (irrelevant
       ^ {|
keep : {A : Set} → .(Irr A) → Irr A
irr (keep [ a ]) = a
pick : .Bool → Irr ℕ
irr (pick true) = 1
irr (pick false) = 0
local : .ℕ → Irr ℕ
irr (local n) = helper n
  where
  helper : ℕ → ℕ
  helper m = m
|}
        );
      (* Outside an irrelevant field the argument stays out of reach. *)
      rejects
        (irrelevant ^ "bad : {A : Set} → .(Irr A) → Irr A\nbad [ a ] = [ a ]\n")
        "cannot match on an irrelevant argument");
  it "should check projections after refining the branch type" (fun () ->
      accepts
        (pair
       ^ {|
mixed : ℕ → ℕ × Bool
mixed zero = 0 , true
fst (mixed (suc n)) = n
snd (mixed (suc n)) = false
ok : mixed 3 ≡ (2 , false)
ok = refl
|}
        );
      let branch field =
        pair
        ^ {|
T : Bool → Set
T true = ℕ × (ℕ → ℕ)
T false = ℕ
branch : (b : Bool) → T b
branch true .fst = 2
|}
        ^ field ^ "branch false = 4\n"
      in
      accepts
        (branch "branch true .snd x = suc x\n"
        ^ "test : snd (branch true) 3 ≡ 4\ntest = refl\n");
      rejects (branch "") "no clause defines the field snd";
      rejects (branch "branch true .snd x = false\n") "!=<")
