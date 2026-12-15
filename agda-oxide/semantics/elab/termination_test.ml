let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "termination" @@ fun it ->
  it "should count a shared solved argument once without losing later calls"
    (fun () ->
      let core = Core.create ~max_steps:256 () in
      let rec repeat n =
        if n = 0 then Core.Def 7
        else
          let child = repeat (n - 1) in
          Core.App (child, child)
      in
      let functions = [ (7, (), (), ()); (9, (), (), ()) ] in
      let shared = repeat 28 in
      let clause = Core.App (shared, Core.App (shared, Core.Def 9)) in
      Test.assert_eq ~expected:[ 9; 7 ]
        (Termination.mentioned_members core functions [] clause);
      Test.assert_eq ~expected:[ 7 ]
        (Termination.mentioned_members core functions [] shared));
  it "should bound table work on a tree of distinct applications" (fun () ->
      let rec tree depth start =
        if depth = 0 then Core.Def start
        else
          let half = 1 lsl (depth - 1) in
          Core.App (tree (depth - 1) start, tree (depth - 1) (start + half))
      in
      let depth = 17 in
      let last = (1 lsl depth) - 1 in
      let functions = [ (0, (), (), ()); (last, (), (), ()) ] in
      let term = tree depth 0 in
      let scan max_steps =
        let core = Core.create ~max_steps () in
        Termination.mentioned_members core functions [] term
      in
      Test.assert_eq ~expected:[ last; 0 ] (scan 4096);
      Test.raises ~expected:"step budget"
        ~matches:(function
          | Core.Resource_exhausted Core.Steps -> true | _ -> false)
        (fun () -> ignore (scan 128)));
  it "should check recursive lets inside postponed constructor arguments"
    (fun () ->
      let source recursive last =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Tree : Set where
  leaf : Tree
  node : Tree → Tree → Tree
data Other : Set where
  alt : Other
  node : Tree → Tree → Other
choose : ∀ {A : Set} → A → A → A
choose x _ = x
f : Nat → Tree
f zero = leaf
f (suc n) =
  let a : Tree
      a = %s
      b : Tree
      b = node a a
      t = choose (node b b) %s
  in t
|}
          recursive last
      in
      accepts ~bare:true (source "f n" "leaf");
      rejects ~bare:true
        (source "f (suc n)" "leaf")
        "termination checking failed";
      rejects ~bare:true (source "f n" "alt") "Other !=< Tree");
  it "should count only fields in the recursive positivity component" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let program head value =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
record R (b : Bool) : Set
record D (b : Bool) : Set
F : Bool → Set
F true = R true
F false = Bool
record R b where
  coinductive
  field
    head : Bool
    out : D b
record D b where
  coinductive
  field get : F b
open D
open R
f : R true
g : D true
head f = |}
        ^ head ^ "\nout f = g\nget g = " ^ value ^ "\n"
      in
      accepts ~bare:true ~options (program "true" "f");
      rejects ~bare:true ~options (program "head f" "f")
        "termination checking failed for f-head";
      rejects ~bare:true ~options
        (program "true" "get (out f)")
        "termination checking failed");
  it "should find calls in later helpers and solved implicit arguments"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let header =
        {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
data Box : Nat → Set where
  box : (n : Nat) → Box n
peek : {n : Nat} → Box n → Nat
peek {n} _ = n
|}
      in
      (* A where helper is declared after the function it belongs to. *)
      rejects ~bare:true ~options
        (header
       ^ "f : Nat → Nat\n\
          f zero = zero\n\
          f (suc n) = h n\n\
         \  where\n\
         \    h : Nat → Nat\n\
         \    h m = f (suc m)\n")
        "termination checking failed for f";
      let implicit argument =
        header ^ "g : Nat → Nat\ng zero = zero\ng (suc n) = peek {" ^ argument
        ^ "} (box _)\n"
      in
      accepts ~bare:true ~options (implicit "g n");
      rejects ~bare:true ~options (implicit "g (suc n)")
        "termination checking failed for g");
  it "should compare a where helper over the variables of its enclosing pattern"
    (fun () ->
      let source pattern argument =
        Printf.sprintf
          {|
f : ℕ → ℕ
f zero = zero
f (suc zero) = zero
f (suc (%s)) = g true
  where
  g : Bool → ℕ
  g false = zero
  g true = f (%s)
|}
          pattern argument
      in
      accepts (source "whole@(suc n)" "n");
      accepts (source "n" "n");
      rejects (source "whole@(suc n)" "whole") "termination checking failed";
      rejects (source "suc n" "suc n") "termination checking failed";
      accepts ~options:"{-# OPTIONS --termination-depth=2 #-}\n"
        (source "whole@(suc n)" "whole"));
  it "should preserve a guard through ordinary mutually recursive paths"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let source last =
        {|
open import Agda.Builtin.Cubical.Path
data Step (A : Set) : Set where
  zero : Step A
  suc : A → Step A
record N : Set where
  coinductive
  field force : Step N
open N
∞ : N
force ∞ = suc ∞
p : N → ∞ ≡ ∞
q : Step N → suc ∞ ≡ suc ∞
force (p n i) = q (force n) i
q zero = λ _ → suc ∞
|}
        ^ last ^ "\n"
      in
      accepts ~bare:true ~options (source "q (suc n) = λ i → suc (p n i)");
      accepts ~bare:true ~options (source "q (suc n) i = suc (p n i)");
      rejects ~bare:true ~options
        (source "q (suc n) = λ i → force (p n i)")
        "termination checking failed");
  it "should follow a recursive field through a defined type family" (fun () ->
      let options = "{-# OPTIONS --safe --cubical --guardedness #-}\n" in
      let source body =
        {|
open import Agda.Primitive
open import Agda.Builtin.Bool
record R : Set
data D : Set
F : Bool → Set
F true = R
F false = Bool
record R where
  coinductive
  field out : D
data D where
  wrap : (b : Bool) → F b → D
open R
f : R
g : D
out f = g
g = |}
        ^ body ^ "\n"
      in
      accepts ~bare:true ~options (source "wrap true f");
      rejects ~bare:true ~options (source "out f") "termination checking failed");
  it "should ensure that structural recursion terminates" (fun () ->
      accepts
        {|
double : ℕ → ℕ
double zero = zero
double (suc n) = suc (suc (double n))
half : ℕ → ℕ
half zero = zero
half (suc zero) = zero
half (suc (suc n)) = suc (half n)
length : {A : Set} → List A → ℕ
length [] = 0
length (_ ∷ xs) = suc (length xs)
|});
  it "should compare the fields of a line at its original coordinate" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source call =
        {|
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data D : Set where
  pt : Nat → Nat → D
  edge : (m n : Nat) → pt m n ≡ pt (suc m) (suc n)
go : D → Nat
go (pt m n) = zero
go (edge m zero i) = zero
go (edge zero (suc n) i) = zero
go (edge (suc m) (suc n) i) = go (edge |}
        ^ call ^ ")\n"
      in
      accepts ~bare:true ~options (source "m n i");
      accepts ~bare:true ~options (source "(suc m) n i");
      List.iter
        (fun call ->
          rejects ~bare:true ~options (source call)
            "termination checking failed")
        [
          "(suc m) (suc n) i"; "n m i"; "m n (primINeg i)"; "m (suc (suc n)) i";
        ]);
  it "should check descent through a function returning a path" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
module _ (S : Set) (s : S) (step : Nat → S) where
  data D : Set where
    pt : D
    hub : {x y : D} → (p : S → x ≡ y) → x ≡ y
  rec : D → Nat
  rec pt = zero
  rec (hub p i) = rec (|}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (source "p s i");
      accepts ~bare:true ~options (source "p (step (rec (p s i))) i");
      List.iter
        (fun argument ->
          rejects ~bare:true ~options (source argument)
            "termination checking failed for rec")
        [ "hub p i"; "hub (λ _ → hub p) i"; "p (step (rec (hub p i))) i" ]);
  it "should inherit descent from a path field with applied endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let tree =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Primitive.Cubical using (I)

data Tree : Set where
  leaf : Tree
  node : (f g : Nat → Tree) → f zero ≡ g zero → Tree

|}
      in
      let accept body = accepts ~bare:true ~options (tree ^ body) in
      let reject body =
        rejects ~bare:true ~options (tree ^ body)
          "termination checking failed for fold"
      in
      let direct argument =
        {|fold : Tree → I → Nat
fold leaf i = zero
fold (node f g p) i = fold (|}
        ^ argument ^ ") i\n"
      in
      accept (direct "p i");
      accept
        {|data Wrap : Set where
  box : Tree → Wrap
fold : Wrap → I → Nat
fold (box leaf) i = zero
fold (box (node f g p)) i = fold (box (p i)) i
|};
      reject (direct "node f g p");
      reject (direct "node f g (λ j → p j)");
      reject
        {|fold : Tree → (f g : Nat → Tree) → f zero ≡ g zero → I → Nat
fold t f g p i = fold (p i) f g p i
|};
      let nested argument =
        {|fold : (Nat → I → I) → Tree → I → Nat
fold at leaf i = zero
fold at (node f g p) i = fold at (p (at (fold at (|}
        ^ argument ^ ") i) i)) i\n"
      in
      accept (nested "p i");
      reject (nested "node f g p"));
  it "should check calls inside arguments of a path with constructed endpoints"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let program argument =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical
data Tree : Set where
  leaf : Tree
  up : Tree → Tree
  box : (x y : Tree) → (Bool → Bool → up x ≡ up y) → Tree
walk : Tree → I → Bool
walk leaf i = true
walk (up t) i = walk t i
walk (box x y p) i = walk (|}
        ^ argument ^ ") i\n"
      in
      accepts ~bare:true ~options (program "p true false i");
      accepts ~bare:true ~options (program "p (walk x i) false i");
      let reject argument =
        rejects ~bare:true ~options (program argument)
          "termination checking failed for walk"
      in
      reject "box x y p";
      reject "p (walk (box x y p) i) false i");
  it "should retain a path field through a local function" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source argument =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
open import Agda.Primitive.Cubical

module _ (S : Set) (s : S) where
  data D : Set where
    pt : D
    hub : {x y : D} → (p : S → x ≡ y) → x ≡ y

  rec : D → Nat
  rec pt = zero
  rec (hub p i) = local i
    where
    local : (j : I) → Nat
    local j = rec (|}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (source "p s j");
      rejects ~bare:true ~options (source "hub p j")
        "termination checking failed");
  it "should retain both dimensions of a path parameter in a local helper"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let source fill =
        {|open import Agda.Builtin.Cubical.Path
open import Agda.Primitive.Cubical

data D : Set where
  pt : D
  cell : (x y : D) (p q : x ≡ y) (r s : p ≡ q) → r ≡ s

copy : D → D
copy pt = pt
copy (cell x y p q r s i j k) = fill i j k
  where
  fill : PathP (λ _ → PathP (λ _ → copy x ≡ copy y)
                     (λ k → copy (p k)) (λ k → copy (q k)))
               (λ j k → copy (r j k)) (λ j k → copy (s j k))
  fill = |}
        ^ fill ^ "\n"
      in
      accepts ~bare:true ~options
        (source
           {|cell (copy x) (copy y) (λ k → copy (p k)) (λ k → copy (q k))
              (λ j k → copy (r j k)) (λ j k → copy (s j k))|});
      rejects ~bare:true ~options
        (source "λ u v w → copy (cell x y p q r s u v w)")
        "termination checking failed for copy";
      rejects ~bare:true ~options (source "fill")
        "termination checking failed for fill");
  it "should require structural descent after an interval pattern" (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source base step =
        {|
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
open import Agda.Builtin.Nat
module _ {A : Set} where
  pass : (Nat → A) → Nat → A
  pass f = f
  law : (λ (x : _ → A) → pass x) ≡ (λ x → x)
  law i f zero = |}
        ^ base ^ "\n  law i f (suc n) = " ^ step ^ "\n"
      in
      let step = "law i (λ k → f (suc k)) n" in
      accepts ~bare:true ~options (source "f zero" step);
      rejects ~bare:true ~options
        (source "f zero" "law i f (suc n)")
        "termination checking failed";
      rejects ~bare:true ~options
        (source "f (suc zero)" step)
        "at the endpoint i0");
  it "should refine a local path by the with-split of an earlier point"
    (fun () ->
      let options = "{-# OPTIONS --cubical --safe #-}\n" in
      let source pragma body =
        {|
open import Agda.Builtin.Bool
open import Agda.Primitive.Cubical
open import Agda.Builtin.Cubical.Path
data D : Set where
  nil : D
  c : D → D
  d : (xs : D) → c xs ≡ c xs
sym : {x y : D} → x ≡ y → y ≡ x
sym p i = p (primINeg i)
|}
        ^ pragma
        ^ {|
module _ (f : D → Bool) where
  go : D → D
  go nil = nil
  go (c xs) with f xs
  ... | true = xs
  ... | false = c (go xs)
  go (d xs i) = |}
        ^ body
      in
      let proof =
        {|
    where
      p : go (c xs) ≡ go (c xs)
      p with f xs
      ... | true = λ _ → xs
      ... | false = λ _ → c (go xs)
|}
      in
      accepts ~bare:true ~options (source "" ("p i" ^ proof));
      accepts ~bare:true ~options
        (source "{-# INLINE sym #-}" ("sym p i" ^ proof));
      rejects ~bare:true ~options
        (source "" ("sym p i" ^ proof))
        "termination checking failed";
      let explicit call =
        source ""
          ({|p i
    where
      p : go (c xs) ≡ go (c xs)
      p j = |} ^ call
         ^ "\n")
      in
      List.iter
        (fun call ->
          rejects ~bare:true ~options (explicit call)
            "termination checking failed")
        [ "go (c xs)"; "go (d xs j)" ]);
  it "should place a constructor one step above its fields" (fun () ->
      (* Upstream's compareTerm': [n , n] is at most [suc n], so the field
         taken from the with-pattern is below it. *)
      let pair = "data _×_ (A B : Set) : Set where\n  _,_ : A → B → A × B\n" in
      let source pattern =
        pair ^ {|
f : ℕ → ℕ
f zero = zero
f (suc n) with |} ^ pattern
        ^ "\n... | a , b = f a\n"
      in
      accepts (source "n , n");
      (* A field equal to the pattern leaves the pair above it, and a
         nullary field is unrelated. Agda 2.8.0 rejects both. *)
      rejects (source "suc n , n") "does not decrease";
      rejects (source "n , zero") "does not decrease");
  it "should not place a record constructor above its fields" (fun () ->
      (* [g]'s call wraps [x], which is at most the record pattern
         [x , y], in [w]. Agda 2.8.0 accepts it when [w] constructs a
         record, with or without eta, and rejects it when [w] is a datatype
         constructor. *)
      let source wrapper =
        wrapper
        ^ {|
data D : Set where
  leaf : D
  c : D → D

record P : Set where
  constructor _,_
  field
    fst snd : D

mutual
  f : W D → ℕ
  f (w leaf) = 0
  f (w (c x)) = g (x , x)

  g : P → ℕ
  g (x , y) = f (w x)
|}
      in
      accepts
        (source
           "record W (A : Set) : Set where\n  constructor w\n  field un : A\n");
      accepts
        (source
           "record W (A : Set) : Set where\n\
           \  pattern\n\
           \  no-eta-equality\n\
           \  constructor w\n\
           \  field un : A\n");
      rejects
        (source "data W (A : Set) : Set where\n  w : A → W A\n")
        "does not decrease");
  it "should compare an implicit function passed on as itself" (fun () ->
      (* [wf] is elaborated as [λ {y} → wf {_y}] against the implicit
         function type of the field. Upstream instantiates and eta-contracts
         the arguments of a call, so [acc wf] rebuilds the pattern. *)
      let source argument =
        {|
data _≤′_ (m : ℕ) : ℕ → Set where
  ≤′-refl : m ≤′ m
  ≤′-step : ∀ {n} → m ≤′ n → m ≤′ suc n

data Acc (x : ℕ) : Set where
  acc : (∀ {y} → suc y ≤′ x → Acc y) → Acc x

data Big (n : ℕ) : Set where
  big : ∀ {y} → suc y ≤′ n → Big n

postulate
  mk : ∀ {n} → Big n
  weaken : ∀ {y x} → suc y ≤′ x → suc y ≤′ x

mutual
  down : ∀ {n} → Acc n → Big n → ℕ
  down (acc wf) (big p) = again (wf p)

  again : ∀ {n} → Acc n → ℕ
  again (acc wf) = down (acc |}
        ^ argument ^ ") mk\n"
      in
      accepts (source "wf");
      accepts (source "(λ {y} p → wf {y} p)");
      (* A lambda that does more than pass its argument on is unrelated.
         Agda 2.8.0 rejects it. *)
      rejects (source "(λ p → wf (weaken p))") "does not decrease";
      rejects (source "(λ {y} p → wf {y} (weaken p))") "does not decrease");
  it "should look through a let definition as upstream substitutes it"
    (fun () ->
      accepts
        {|
g : ℕ → ℕ
g zero = zero
g (suc n) = let m = n in h m
  where
  h : ℕ → ℕ
  h k = g k

f : ℕ → ℕ
f zero = zero
f (suc n) =
  let id : ℕ → ℕ
      id x = x
  in f (id n)
|};
      rejects {|
g : ℕ → ℕ
g zero = zero
g (suc n) = let m = suc n in g m
|}
        "does not decrease";
      rejects
        {|
f : ℕ → ℕ
f zero = zero
f (suc n) =
  let id : ℕ → ℕ
      id x = x
  in f (id (suc n))
|}
        "does not decrease");
  it "should keep calls through a let-bound record match subject to termination"
    (fun () ->
      rejects
        {|
record Pair : Set where
  constructor _,_
  field fst snd : ℕ

f : ℕ → ℕ
f zero = zero
f (suc n) =
  let first : Pair → ℕ
      first (x , y) = x
  in f (first (suc n , n))
|}
        "does not decrease");
  it "should ensure that a call that does not decrease is rejected" (fun () ->
      rejects "loop : ℕ → ℕ\nloop n = loop n\n"
        "termination checking failed for loop";
      rejects "grow : ℕ → ℕ\ngrow n = grow (suc n)\n"
        "termination checking failed for grow";
      rejects "bad : ℕ → ℕ\nbad zero = zero\nbad (suc n) = bad (suc n)\n"
        "termination checking failed for bad";
      rejects "x : ℕ\nx = x\n" "termination checking failed for x");
  it "should follow recursive arguments through applied module members"
    (fun () ->
      let source member argument =
        "module M (X : Set) where\n  " ^ member
        ^ " T : Set where\nBad : Set\nopen M " ^ argument ^ "\nBad = T\n"
      in
      List.iter
        (fun member ->
          accepts (source member "ℕ");
          rejects (source member "Bad") "termination checking failed for Bad")
        [ "data"; "record" ];
      rejects
        {|
module M (X : Set) where
  data T : Set where
Bad : Set
Bad = T
  where
    open M Bad
|}
        "termination checking failed for Bad");
  it "should count a smaller numeral below a literal pattern" (fun () ->
      (* As pinned Agda 2.8.0: a numeral is a proper subterm of a larger
         literal pattern, and the same numeral is no decrease. *)
      accepts "f : ℕ → ℕ\nf 5 = f 3\nf _ = 0\n";
      rejects "f : ℕ → ℕ\nf 3 = f 3\nf _ = 0\n"
        "termination checking failed for f");
  it "should ensure that an INLINE function never hides a call" (fun () ->
      (* The pragma alone proves nothing: without descent the call fails. *)
      rejects
        "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n\
         compose f g = λ x → f (g x)\n\
         {-# INLINE compose #-}\n\
         loop : ℕ → ℕ\n\
         loop = compose suc loop\n"
        "termination checking failed for loop";
      (* An argument the body drops keeps its call, so it is not inlined. *)
      rejects
        "const : ℕ → ℕ → ℕ\n\
         const x _ = x\n\
         {-# INLINE const #-}\n\
         f : ℕ → ℕ\n\
         f x = const zero (f x)\n"
        "termination checking failed for f";
      (* Without the pragma, the composition is an opaque call. *)
      rejects
        "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n\
         compose f g = λ x → f (g x)\n\
         down : ℕ → ℕ\n\
         down zero = zero\n\
         down (suc n) = compose suc down n\n"
        "termination checking failed for down";
      accepts
        "compose : (ℕ → ℕ) → (ℕ → ℕ) → ℕ → ℕ\n\
         compose f g = λ x → f (g x)\n\
         {-# INLINE compose #-}\n\
         down : ℕ → ℕ\n\
         down zero = zero\n\
         down (suc n) = compose suc down n\n");
  it "should keep the subterms that shifting and substitution leave unchanged"
    (fun () ->
      let x = Core.explicit "x" in
      let closed =
        [
          Core.Def 7;
          Core.Lam (x, Core.App (Core.Var 0, Core.Def 7));
          Core.Pi (x, Core.Def 7, Core.Var 0);
          Core.Proj (Core.Def 7, 0, 9);
          Core.Sort (Core.Universe (Core.Def 7));
          Core.Sort (Core.Proposition (Core.Def 7));
          Core.Sort (Core.Strict (Core.Def 7));
          Core.Sort Core.Level_universe;
        ]
      in
      List.iter
        (fun term ->
          Test.require
            (Termination.shift 0 2 term == term)
            "shifting a closed term copied it";
          Test.require
            (Termination.substitute 1 [| Core.Def 3 |] term == term)
            "substituting into a closed term copied it")
        closed;
      let open_ = Core.Var 0 in
      List.iter
        (fun (term, shifted, substituted) ->
          Test.assert_eq ~expected:shifted (Termination.shift 0 2 term);
          Test.assert_eq ~expected:substituted
            (Termination.substitute 1 [| Core.Def 3 |] term))
        [
          ( Core.Lam (x, Core.Var 1),
            Core.Lam (x, Core.Var 3),
            Core.Lam (x, Core.Def 3) );
          ( Core.Pi (x, open_, Core.Var 0),
            Core.Pi (x, Core.Var 2, Core.Var 0),
            Core.Pi (x, Core.Def 3, Core.Var 0) );
          ( Core.Pi (x, Core.Def 7, Core.Var 1),
            Core.Pi (x, Core.Def 7, Core.Var 3),
            Core.Pi (x, Core.Def 7, Core.Def 3) );
          ( Core.App (Core.Def 7, open_),
            Core.App (Core.Def 7, Core.Var 2),
            Core.App (Core.Def 7, Core.Def 3) );
          ( Core.App (open_, Core.Def 7),
            Core.App (Core.Var 2, Core.Def 7),
            Core.App (Core.Def 3, Core.Def 7) );
          ( Core.Proj (open_, 0, 9),
            Core.Proj (Core.Var 2, 0, 9),
            Core.Proj (Core.Def 3, 0, 9) );
          ( Core.Sort (Core.Universe open_),
            Core.Sort (Core.Universe (Core.Var 2)),
            Core.Sort (Core.Universe (Core.Def 3)) );
          ( Core.Sort (Core.Proposition open_),
            Core.Sort (Core.Proposition (Core.Var 2)),
            Core.Sort (Core.Proposition (Core.Def 3)) );
          ( Core.Sort (Core.Strict open_),
            Core.Sort (Core.Strict (Core.Var 2)),
            Core.Sort (Core.Strict (Core.Def 3)) );
        ]);
  it "should substitute inlined arguments without capture or escape" (fun () ->
      (* Conformance with `substitute-weakened` and `substitute-scoped` in
         termination.agda, on terms with every binder shape. *)
      let x = Core.explicit "x" in
      let level = Core.Sort (Core.Universe (Core.Var 0)) in
      let terms =
        [
          Core.Var 0;
          Core.Var 3;
          Core.Def 7;
          Core.Lam (x, Core.App (Core.Var 0, Core.Var 1));
          Core.Pi
            (x, Core.Var 2, Core.Lam (x, Core.App (Core.Var 1, Core.Var 4)));
          Core.App (Core.Proj (Core.Var 1, 0, 9), level);
          Core.Lam
            ( x,
              Core.Pi (x, Core.Var 1, Core.Sort (Core.Proposition (Core.Var 2)))
            );
        ]
      in
      let rec free_below bound depth = function
        | Core.Var index -> index < depth + bound
        | Core.Def _ | Core.Con _ | Core.Meta _ | Core.Lit _
        | Core.Sort
            ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
            | Core.Interval_universe | Core.Level_universe | Core.Size_universe
              ) ->
            true
        | Core.Lam (_, body) -> free_below bound (depth + 1) body
        | Core.Pi (_, domain, body) ->
            free_below bound depth domain && free_below bound (depth + 1) body
        | Core.App (fn, argument) ->
            free_below bound depth fn && free_below bound depth argument
        | Core.Proj (record, _, _) -> free_below bound depth record
        | Core.Sort
            (Core.Universe level | Core.Proposition level | Core.Strict level)
          ->
            free_below bound depth level
      in
      for count = 0 to 3 do
        let arguments =
          Array.init count (fun slot ->
              Core.App (Core.Var slot, Core.Lam (x, Core.Var 0)))
        in
        List.iter
          (fun term ->
            Test.assert_eq ~expected:term
              (Termination.substitute count arguments
                 (Termination.shift 0 count term));
            let outer = 4 in
            if free_below (count + outer) 0 term then
              Test.require
                (free_below outer 0
                   (Termination.substitute count arguments term))
                "a substituted term escapes its scope")
          terms
      done);
  it "should keep exactly the arguments that occurs reports" (fun () ->
      (* Conformance with `substitute-keeps` and `substitute-ignores` in
         termination.agda: each argument is a distinct marker, so it is in
         the result exactly when `occurs` holds for its index. *)
      let x = Core.explicit "x" in
      let terms =
        [
          Core.Var 0;
          Core.Var 2;
          Core.Lam (x, Core.App (Core.Var 1, Core.Var 3));
          Core.Pi
            (x, Core.Var 0, Core.Lam (x, Core.App (Core.Var 2, Core.Var 0)));
          Core.App
            ( Core.Proj (Core.Var 1, 0, 9),
              Core.Sort (Core.Universe (Core.Var 2)) );
        ]
      in
      let rec mentions marker = function
        | Core.Def id -> id = marker
        | Core.Var _ | Core.Con _ | Core.Meta _ | Core.Lit _
        | Core.Sort
            ( Core.Omega _ | Core.Strict_omega _ | Core.Proposition_omega _
            | Core.Interval_universe | Core.Level_universe | Core.Size_universe
              ) ->
            false
        | Core.Lam (_, body) -> mentions marker body
        | Core.Pi (_, domain, body) ->
            mentions marker domain || mentions marker body
        | Core.App (fn, argument) ->
            mentions marker fn || mentions marker argument
        | Core.Proj (record, _, _) -> mentions marker record
        | Core.Sort
            (Core.Universe level | Core.Proposition level | Core.Strict level)
          ->
            mentions marker level
      in
      for count = 1 to 3 do
        let arguments =
          Array.init count (fun index -> Core.Def (100 + index))
        in
        List.iter
          (fun term ->
            let result = Termination.substitute count arguments term in
            for index = 0 to count - 1 do
              Test.assert_eq
                ~expected:(Termination.occurs count index term)
                (mentions (100 + index) result)
            done)
          terms
      done);
  it "should preserve descent with a wide enclosing telescope" (fun () ->
      let parameters = List.init 144 (Printf.sprintf "n%d") in
      let source call =
        Printf.sprintf
          "module Wide (%s : ℕ) where\n\
          \  count : ℕ → ℕ\n\
          \  count zero = n0\n\
          \  count (suc n) = count %s\n"
          (String.concat " " parameters)
          call
      in
      accepts (source "n");
      rejects (source "(suc n)") "termination checking failed for count";
      (* Lexicographic descent needs the unchanged argument to be not
         larger in the wide matrix, and the growing one compared too. *)
      let lexicographic call =
        Printf.sprintf
          "module Wide (%s : ℕ) where\n\
          \  f : ℕ → ℕ → ℕ\n\
          \  f (suc a) b = f a (suc b)\n\
          \  f zero (suc b) = %s\n\
          \  f zero zero = n0\n"
          (String.concat " " parameters)
          call
      in
      accepts (lexicographic "f zero b");
      rejects
        (lexicographic "f (suc zero) b")
        "termination checking failed for f");
  it "should use the index shape established by an indexed pattern" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let counter =
        {|
data Counter : ℕ → Set where
  finish : Counter zero
  step : {n : ℕ} → Counter n → Counter (suc n)

copy : {n : ℕ} → Counter n → Counter n
copy x = x

count : {n : ℕ} → Counter n → ℕ
count finish = zero
|}
      in
      accepts ~options
        (counter
       ^ {|
count (step rest) = suc (count (copy rest))

example : count (step (step finish)) ≡ 2
example = refl
|}
        );
      rejects ~options
        (counter ^ "count (step rest) = count (copy (step rest))\n")
        "termination checking failed for count";
      rejects ~options
        (counter ^ "count (step rest) = count (copy (step (step rest)))\n")
        "termination checking failed for count");
  let indexed_steps payload =
    {|
data Steps : ℕ → ℕ → Set where
  empty : ∀ {i} → Steps i i
  step : ∀ {i j k} → |}
    ^ payload
    ^ {| → Steps j k → Steps i k

steps : ∀ {i k} → Steps i k → ℕ
steps empty = zero
steps (step p empty) = zero
|}
  in
  it "should recognize a reconstructed indexed tail at successive splits"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical-compatible #-}\n" in
      let prefix = indexed_steps "i ≡ j" in
      let call argument =
        prefix ^ "steps (step p (step q rest)) = steps " ^ argument ^ "\n"
      in
      accepts ~options (call "(step q rest)");
      accepts ~options
        (prefix
       ^ {|
steps (step p (step q empty)) = zero
steps (step p (step q (step r rest))) = steps (step q (step r rest))
|}
        );
      rejects ~options (call "(step p (step q rest))") "does not decrease";
      rejects ~options
        (call "(step refl (step p (step q rest)))")
        "does not decrease");
  it "should distinguish an indexed tail from one with a different start"
    (fun () ->
      (* Both endpoints are hidden. Rebuilding the same visible fields
         with the outer start does not reproduce the inner pattern. *)
      rejects ~options:"{-# OPTIONS --safe --cubical-compatible #-}\n"
        (indexed_steps "ℕ"
       ^ {|
steps {i = i} (step p (step q rest)) = steps (step {i = i} q rest)
|}
        )
        "does not decrease");
  it "should ignore dotted higher constructors but keep ordinary descent"
    (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let family =
        {|
open import Agda.Builtin.Cubical.Path renaming (_≡_ to Path)
data N : Set where
  start : N
  next : N → N
  step : (x : N) → Path (next x) x
data Seen : N → Set where
  seen : (x : N) → Seen (next x)
|}
      in
      accepts ~options
        (family
       ^ {|
count : ℕ → (x : N) → Seen x → ℕ
count zero x p = zero
count (suc n) .(next x) (seen x) = count n (next x) (seen x)
|}
        );
      rejects ~options
        (family
       ^ {|
loop : (all : (x : N) → Seen x) → (x : N) → Seen x → ℕ
loop all .(next x) (seen x) = loop all x (all x)
|}
        )
        "termination checking failed for loop");
  it "should count descent only at datatypes without K" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      (* At the type [X], [f] is smaller than [wrap f] only because matching
         [refl] identified [X] with [WOne]. *)
      let wrapped =
        {|
data WOne : Set
FOne : Set

data WOne where
  wrap : FOne → WOne
FOne = ⊥ → WOne

postulate iso : WOne ≡ FOne

noo : (X : Set) → (WOne ≡ X) → X → ⊥
noo .WOne refl (wrap f) = noo FOne iso f
|}
      in
      rejects ~options wrapped "termination checking failed for noo";
      accepts wrapped;
      accepts ~options
        {|
data Tree : Set where
  leaf : Tree
  node : (ℕ → Tree) → Tree

depth : Tree → ℕ
depth leaf = zero
depth (node branch) = suc (depth (branch zero))

sum : {A : Set} → (A → ℕ) → List A → ℕ
sum f [] = zero
sum f (x ∷ xs) = f x + sum f xs
|});
  it "should ensure that lexicographic descent is found" (fun () ->
      accepts
        {|
ack : ℕ → ℕ → ℕ
ack zero n = suc n
ack (suc m) zero = ack m (suc zero)
ack (suc m) (suc n) = ack m (ack (suc m) n)
|};
      (* Arguments may swap as long as every cycle decreases. *)
      accepts {|
swap : ℕ → ℕ → ℕ
swap zero n = n
swap (suc m) n = swap n m
|});
  it "should ensure that mutual recursion is checked as a group" (fun () ->
      accepts
        {|
even : ℕ → Bool
odd : ℕ → Bool
even zero = true
even (suc n) = odd n
odd zero = false
odd (suc n) = even n
|};
      rejects {|
ping : ℕ → ℕ
pong : ℕ → ℕ
ping n = pong n
pong n = ping n
|}
        "termination checking failed");
  it "should preserve descent through a projected function field" (fun () ->
      let options = "{-# OPTIONS --safe --cubical #-}\n" in
      let program argument =
        {|
open import Agda.Builtin.Bool
open import Agda.Builtin.Sigma
data Tree : Set where
  leaf : Tree
  node : Σ (Bool → Tree) (λ _ → Bool) → Tree
choose : Σ (Bool → Tree) (λ _ → Bool) → Bool → Tree
choose p b = node p
walk : Tree → Bool
walk leaf = true
walk (node p) = walk (|}
        ^ argument ^ ")\n"
      in
      accepts ~bare:true ~options (program "fst p false");
      accepts ~bare:true ~options (program "p .fst false");
      let reject argument =
        rejects ~bare:true ~options (program argument)
          "termination checking failed for walk"
      in
      reject "node p";
      reject "choose p false";
      reject "node (fst p , true)");
  it "should combine a record projection with descent through a datatype"
    (fun () ->
      accepts
        {|
record More : Set
data Many : Set

record More where
  inductive
  constructor more
  field
    first : ℕ
    rest : Many

data Many where
  done : Many
  next : More → Many
open More

module _ (f : ℕ → ℕ) where
  map-more : More → More
  map-many : Many → Many

  first (map-more xs) = f (first xs)
  rest (map-more xs) = map-many (rest xs)

  map-many done = done
  map-many (next xs) = next (map-more xs)

example : first (map-more suc (more zero done)) ≡ suc zero
example = refl

count-more : More → ℕ
count-many : Many → ℕ
count-more xs = suc (count-many (xs .rest))
count-many done = zero
count-many (next xs) = count-more xs

two : count-many (next (more zero (next (more zero done)))) ≡ 2
two = refl
|});
  it "should reject a cycle that projects and rebuilds the same record"
    (fun () ->
      rejects
        {|
record Box : Set where
  constructor box
  field get : ℕ
open Box

from-box : Box → ℕ
from-nat : ℕ → ℕ
from-box x = from-nat (get x)
from-nat n = from-box (box n)
|}
        "termination checking failed");
  it "should require strict descent beyond eta-record wrappers" (fun () ->
      let wrappers directive =
        {|
record WrapA : Set
record WrapB : Set

record WrapA where
  inductive
|}
        ^ directive
        ^ {|
  constructor into-a
  field get-b : WrapB

record WrapB where
  inductive
|}
        ^ directive
        ^ {|
  constructor into-b
  field get-a : WrapA
open WrapB

count-a : WrapA → ℕ
count-b : WrapB → ℕ
count-a (into-a value) = count-b value
count-b value = count-a (get-a value)
|}
      in
      rejects (wrappers "") "cannot match on the record WrapA";
      rejects (wrappers "  eta-equality") "termination checking failed");
  it
    "should ensure that recursion under a with or a local definition is tracked"
    (fun () ->
      accepts
        {|
_≤?_ : ℕ → ℕ → Bool
zero ≤? _ = true
suc m ≤? zero = false
suc m ≤? suc n = m ≤? n
insert : ℕ → List ℕ → List ℕ
insert x [] = x ∷ []
insert x (y ∷ ys) with x ≤? y
... | true = x ∷ y ∷ ys
... | false = y ∷ insert x ys
sum : List ℕ → ℕ
sum [] = 0
sum (x ∷ xs) = go x
  where
  go : ℕ → ℕ
  go n = n + sum xs
|};
      rejects {|
f : ℕ → ℕ
f n with n
... | m = f m
|}
        "termination checking failed");
  it "should ensure that a smaller argument must come from a pattern" (fun () ->
      (* The predecessor is computed, not matched, so nothing is known about it. *)
      rejects
        {|
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n
f : ℕ → ℕ
f zero = zero
f (suc n) = f (pred (suc n))
|}
        "termination checking failed for f";
      (* Nor is a call argument simplified by computation. *)
      rejects "g : ℕ → ℕ\ng zero = zero\ng (suc n) = g (0 + n)\n"
        "termination checking failed for g";
      (* An argument solved by unification is looked through. *)
      accepts
        {|
data Vec (A : Set) : ℕ → Set where
  [] : Vec A zero
  _∷ᵛ_ : ∀ {n} → A → Vec A n → Vec A (suc n)
count : ∀ {A} {n} → Vec A n → ℕ
count [] = 0
count (x ∷ᵛ xs) = suc (count xs)
|});
  it "should keep the shape of a recursive argument inferred from a proof"
    (fun () ->
      let declarations =
        {|
pred : ℕ → ℕ
pred zero = zero
pred (suc n) = n
postulate
  P : ℕ → Set
  down : ∀ {n} → P n → P (pred n)
  step : ∀ {n} → P (suc n) → P n

|}
      in
      let explicit =
        declarations
        ^ "go : (n : ℕ) → P n → ℕ\ngo zero p = zero\ngo (suc n) p = go "
      and implicit =
        declarations
        ^ "go : {n : ℕ} → P n → ℕ\ngo {zero} p = zero\ngo {suc n} p = go "
      in
      accepts (explicit ^ "n (down p)\n");
      accepts (explicit ^ "_ (step p)\n");
      accepts (implicit ^ "(step p)\n");
      rejects (implicit ^ "(down p)\n") "termination checking failed";
      rejects (explicit ^ "_ (down p)\n") "termination checking failed";
      rejects
        (explicit ^ "(pred (suc n)) (down p)\n")
        "termination checking failed");
  it "should compare a local definition's calls where it is used" (fun () ->
      let tree =
        {|
data _∼_⊔_ : ℕ → ℕ → ℕ → Set where
  ∼+ : ∀ {n} → n ∼ suc n ⊔ suc n
  ∼0 : ∀ {n} → n ∼ n ⊔ n
  ∼- : ∀ {n} → suc n ∼ n ⊔ suc n
data Tree : ℕ → Set where
  leaf : Tree 0
  node : ∀ {l r h} → Tree l → Tree r → l ∼ r ⊔ h → Tree (suc h)
|}
      in
      (* Matching [bal] in the with-function shows that [h] decreases at
         the uses of [p]. *)
      accepts
        (tree
       ^ {|
g : ∀ {h} → Tree (suc h) → ℕ
g (node leaf _ _) = 0
g (node t@(node _ _ _) _ bal) using p ← g t with bal
... | ∼+ = p
... | ∼0 = p
... | ∼- = p
|}
        );
      (* Without that match the with-function knows nothing about [h]. *)
      rejects
        (tree
       ^ {|
g : ∀ {h} → Tree (suc h) → ℕ
g (node leaf _ _) = 0
g (node t@(node _ _ _) _ bal) using p ← g t with bal
... | _ = p
|}
        )
        "termination checking failed for g";
      (* A definition reached through another is used as well. *)
      rejects
        {|
data T : Set where
  leaf : T
  node : T → T → T
g : T → ℕ
g leaf = 0
g (node l@(node _ _) r) with l
... | leaf = 0
... | node _ _ using m ← g l = m
g (node leaf r) = 1
|}
        "termination checking failed for g");
  it "should follow a with-abstracted value into the clauses that match it"
    (fun () ->
      (* Pinned Agda 2.8.0 inlines with-functions to check termination and
         accepts each of these, and rejects the last. *)
      accepts
        {|
f : ℕ → ℕ
f zero = 0
f (suc n) with suc n
... | zero = 0
... | suc m = f m
|};
      accepts
        {|
f : ℕ → ℕ
f zero = 0
f (suc n) with 3
... | zero = 0
... | suc m = f n
|};
      accepts
        {|
f : ℕ → ℕ
f zero = 0
f (suc n) with 0
... | zero = f n
... | suc m = 0
|};
      accepts
        {|
record Pair : Set where
  constructor _,_
  field
    fst snd : ℕ

split : ℕ → Pair
split n = n , n

f : ℕ → ℕ
f zero = 0
f (suc n) with split n
... | (a , b) = f n
|};
      rejects "f : ℕ → ℕ\nf n with 2\n... | zero = 0\n... | suc m = f m\n"
        "termination checking failed for f");
  (* Sized cases agree with pinned Agda 2.8.0. A variable of type [Size< i]
     is below [i] only where Agda's [usableSizeVars] admits it. *)
  let sized = "{-# OPTIONS --sized-types #-}\n" in
  let unguarded = "{-# OPTIONS --sized-types --no-guardedness #-}\n" in
  let size = "open import Agda.Builtin.Size\n" in
  let accessible =
    size
    ^ {|data Acc (i : Size) : Set where
  acc : ((j : Size< i) → Acc j) → Acc i
|}
  in
  let unit = "record ⊤ : Set where\n" in
  let below declaration =
    size ^ unit ^ declaration
    ^ {|
postulate
  any : ∀ i → Below i
f : ∀ i → Below i → ⊤
f i (below j) = f j (any j)
|}
  in
  let thunk =
    {|record S (i : Size) : Set where
  coinductive
  field force : ∀ {j : Size< i} → S j
open S
|}
  in
  let successors =
    size
    ^ {|data Nat : Size → Set where
  zero : ∀ {i} → Nat (↑ i)
  suc : ∀ {i} → Nat i → Nat (↑ i)
postulate
  any : ∀ i → Nat i
|}
  in
  it "should not count a plain size argument below its bound" (fun () ->
      rejects ~options:sized
        (accessible
       ^ {|wf : ∀ i → (j : Size< i) → Acc j
wf i j = acc (wf j)
stuck : Acc ∞ → ⊥
stuck (acc f) = stuck (f ∞)
absurd : ⊥
absurd = stuck (wf (↑ ∞) ∞)
|}
        )
        "termination checking failed for wf";
      rejects ~options:sized
        (accessible
       ^ {|wf : ∀ i → (j : Size< i) → Acc j
wf i j = acc go
  where
  go : (k : Size< j) → Acc k
  go k = wf j k
|}
        )
        "termination checking failed for wf");
  it "should read the sizes of a clause with literal and equality patterns"
    (fun () ->
      (* [refl]'s target index is its parameter, which aliases no field,
         and the literal column binds nothing. *)
      accepts ~options:sized
        (below
           "data Below (i : Size) : Set where\n  below : Size< i → Below i\n"
        ^ {|g : (n : ℕ) → n ≡ n → ∀ i → Below i → ⊤
g 0 refl i (below j) = g 0 refl j (any j)
g (suc n) refl i b = g n refl i b
|}
        ));
  it "should count a size bound by a constructor pattern below its bound"
    (fun () ->
      accepts ~options:sized
        (size
       ^ {|data Nat (i : Size) : Set where
  zero : Nat i
  suc : (j : Size< i) → Nat j → Nat i
postulate
  sub : ∀ i → Nat i → Nat ∞ → Nat i
div : ∀ i → Nat i → Nat ∞ → Nat i
div i zero m = zero
div i (suc j n) m = suc j (div j (sub j n m) m)
|}
        );
      (* The index of the constructor's target identifies its field with
         the matched variable's index. *)
      accepts ~options:sized
        (size
       ^ {|data Nat : Size → Set where
  zero : ∀ {i} → Nat i
  suc : ∀ {i} (j : Size< i) → Nat j → Nat i
postulate
  sub : ∀ {i} → Nat i → Nat ∞ → Nat i
div : ∀ i → Nat i → Nat ∞ → Nat i
div i zero m = zero
div i (suc j n) m = suc j (div j (sub n m) m)
|}
        );
      accepts ~options:sized
        (below
           "data Below (i : Size) : Set where\n  below : Size< i → Below i\n");
      accepts ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  inductive\n\
           \  no-eta-equality\n\
           \  pattern\n\
           \  constructor below\n\
           \  field j : Size< i\n");
      (* A record with eta, or one not declared inductive, may be
         coinductive for all Agda knows. *)
      rejects ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  constructor below\n\
           \  field j : Size< i\n")
        "termination checking failed for f";
      rejects ~options:sized
        (below
           "record Below (i : Size) : Set where\n\
           \  no-eta-equality\n\
           \  pattern\n\
           \  constructor below\n\
           \  field j : Size< i\n")
        "termination checking failed for f");
  it "should count sizes after a coinductive projection only" (fun () ->
      (* The clause is eta-expanded over [(k : Size< j) → S k]. *)
      accepts ~options:unguarded
        (size
       ^ {|record S (i : Size) : Set where
  coinductive
  field force : (k : Size< i) → S k
open S
f : ∀ i → (j : Size< i) → S j
f i j .force = f j
|}
        );
      rejects ~options:sized
        (size
       ^ {|record R (i : Size) : Set where
  inductive
  no-eta-equality
  field out : (j : Size< i) → R j
open R
f : ∀ i → R i
f i .out j = f j
|}
        )
        "termination checking failed for f-out";
      (* A column without structural descent under --without-K still offers
         its variable. *)
      accepts
        ~options:"{-# OPTIONS --sized-types --without-K --no-guardedness #-}\n"
        (size
       ^ {|record S (i : Size) : Set₁ where
  coinductive
  field force : (A : Set) → {j : Size< i} → S j
open S
f : ∀ i → S i
f i .force A {j} = f j
|}
        ));
  it "should not see a size variable below a dot pattern" (fun () ->
      rejects ~options:unguarded
        (size ^ thunk
       ^ {|data D : Size → Set where
  c : D ∞
  d : ∀ {i} → D i
g : ∀ i → D i → S i
g .∞ c .force {j} = g j d
g i d .force {j} = g j d
|}
        )
        "termination checking failed for g-force";
      accepts ~options:unguarded
        (size ^ thunk
       ^ {|data D : Size → Set where
  d : ∀ {i} → D i
g : ∀ i → D i → S i
g i d .force {j} = g j d
|}
        ));
  it "should let a size successor cancel an increase" (fun () ->
      (* [j : Size< ↑ k] is below the pattern [↑ k], but only as large as
         [k]. *)
      accepts ~options:unguarded
        (successors ^ thunk
       ^ {|f : ∀ i → Nat i → S i
f .(↑ k) (zero {k}) .force {j} = f j (any j)
f .(↑ k) (suc {k} n) .force {j} = f k n
|}
        );
      rejects ~options:unguarded
        (successors ^ thunk
       ^ {|g : ∀ k → Nat (↑ k) → S (↑ k)
g k n .force {j} = g j (any (↑ j))
|})
        "termination checking failed for g-force");
  it "should look through INLINE functions given lambdas, types, and sorts"
    (fun () ->
      (* Agda 2.8.0 accepts each call once the INLINE function is unfolded. *)
      accepts
        {|app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
{-# INLINE app #-}
f : ℕ → ℕ
f zero = zero
f (suc n) = app (λ m → f m) n
cst : {A : Set} {B : Set₂} → A → B → A
cst a _ = a
{-# INLINE cst #-}
g : ℕ → ℕ
g zero = zero
g (suc n) = cst (g n) ((x : ℕ) → Set)
cst1 : {A : Set} {B : Set₁} → A → B → A
cst1 a _ = a
{-# INLINE cst1 #-}
h : ℕ → ℕ
h zero = zero
h (suc n) = cst1 (h n) (λ (X : Set) → X → X)
|};
      rejects
        {|app : (ℕ → ℕ) → ℕ → ℕ
app g x = g x
{-# INLINE app #-}
f : ℕ → ℕ
f zero = zero
f (suc n) = app (λ m → f (suc m)) n
|}
        "termination checking failed for f");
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
|});
  it "should compare arguments with patterns as Agda's compareTerm' does"
    (fun () ->
      (* Pinned Agda 2.8.0 rejects the first: it counts the closed [zero]
         below [suc zero], but keeps only the least informative of the
         composed calls, and the call itself repeats without a decrease.
         The same holds with the literal [0] and the pattern [1]. *)
      rejects
        "f : ℕ → ℕ → ℕ\n\
         f zero y = zero\n\
         f (suc zero) y = f y zero\n\
         f (suc (suc x)) y = y\n"
        "termination checking failed for f";
      rejects
        "f : ℕ → ℕ → ℕ\nf zero y = zero\nf 1 y = f y 0\nf (suc (suc x)) y = y\n"
        "termination checking failed for f";
      (* Agda accepts these: [suc zero] is below [suc (suc zero)]; an
         increase by one is cancelled by a decrease by two; a nullary
         constructor is not larger than any pattern. *)
      accepts
        {|f : ℕ → ℕ → ℕ
f zero y = zero
f (suc zero) y = y
f (suc (suc zero)) y = f y (suc zero)
f (suc (suc (suc x))) y = y
g : ℕ → ℕ → ℕ
g zero y = zero
g (suc zero) y = y
g (suc (suc x)) y = g (suc y) x
mutual
  h : ℕ → ℕ → ℕ
  h zero y = suc (k y)
  h (suc x) zero = l x
  h (suc x) (suc y) = suc (l x)
  k : ℕ → ℕ
  k zero = zero
  k (suc zero) = zero
  k (suc (suc x)) = l (suc x)
  l : ℕ → ℕ
  l x = h zero zero
|};
      (* [suc n] is not a part of [suc (suc (suc k))]: its field [n] is no
         constructor pattern. [g 3 3] loops, and Agda rejects it. *)
      rejects
        "g : ℕ → ℕ → ℕ\ng (suc (suc (suc k))) n = g (suc n) n\ng _ _ = zero\n"
        "termination checking failed for g";
      (* Swapping the fields of a pair is no decrease, whichever field each
         projection names. *)
      rejects
        {|data _×_ (A B : Set) : Set where
  _,_ : A → B → A × B
record P : Set where
  constructor _&_
  field
    one : ℕ
    two : ℕ
swap : ℕ × ℕ → ℕ
swap (a , b) = swap (b , a)
turn : P → ℕ
turn (a & b) = turn (b & a)
|}
        "termination checking failed for swap";
      (* A loop that does not decrease stays rejected. *)
      rejects
        "f : ℕ → ℕ → ℕ\n\
         f zero y = zero\n\
         f (suc zero) y = f y (suc zero)\n\
         f (suc (suc x)) y = y\n"
        "termination checking failed for f");
  it "should keep eta expansion for aliases that expose a function" (fun () ->
      let source result call =
        Printf.sprintf
          {|open import Agda.Builtin.Nat using (Nat; zero; suc)
Result : Nat → Set
Result n = %s
mutual
  f : (x : Nat) → Result x
  f x = g x
  g : (x : Nat) → Result x
  %s
|}
          result call
      in
      let function_case y =
        source "Nat → Nat" ("g x zero = zero\n  g x (suc y) = f x " ^ y)
      in
      (* Check both the syntactic Cubical shortcut and the evaluated
         datatype head used after instantiation without path builtins. *)
      let check options =
        accepts ~options ~bare:true (function_case "y");
        let reject src =
          rejects ~options ~bare:true src "termination checking failed"
        in
        reject (function_case "(suc y)");
        accepts ~options ~bare:true
          (source "Nat" "g zero = zero\n  g (suc n) = f n");
        reject (source "Nat" "g x = f x")
      in
      check "{-# OPTIONS --safe --cubical #-}\n";
      check "{-# OPTIONS --safe --without-K #-}\n");
  it "should eta-expand a clause over the rest of its type" (fun () ->
      (* Agda's [etaExpandClause]: [f x = g x] is checked as
         [f x y = g x y], so the call from [g] decreases [f]'s second
         parameter. Pinned Agda 2.8.0 accepts the first and rejects the
         second. *)
      let source call =
        "mutual\n\
        \  f : ℕ → ℕ → ℕ\n\
        \  f x = g x\n\
        \  g : ℕ → ℕ → ℕ\n\
        \  g x zero = zero\n\
        \  g x (suc y) = " ^ call ^ "\n"
      in
      accepts (source "f x y");
      rejects (source "f x (suc y)") "termination checking failed");
  it "should count a decrease up to the termination depth" (fun () ->
      (* [f → g] decreases by two and [g → f] increases by one. Agda accepts
         this at depth 2 and rejects it at the default depth 1. *)
      let body =
        {|f : ℕ → ℕ
g : ℕ → ℕ
f zero = zero
f (suc zero) = suc zero
f (suc (suc x)) = g x
g y = f (suc y)
|}
      in
      accepts ~options:"{-# OPTIONS --termination-depth=2 #-}\n" body;
      rejects body "termination checking failed")

(* Generated call graphs compared with pinned Agda 2.8.0. *)
let () =
  describe "termination differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* One to three functions f0… over ℕ of one or two arguments, defined in
     one mutual block. Each splits its arguments by one of a few covering
     shapes, and each right-hand side calls functions of the block with
     arguments built from the pattern variables. *)
  let generate state =
    let functions = 1 + pick state 3 in
    let arity = Array.init functions (fun _ -> 1 + pick state 2) in
    (* The clause shapes of a function: each clause is its patterns and the
       variables they bind. *)
    let shapes f =
      let rest = if arity.(f) = 2 then [ ("y", [ "y" ]) ] else [] in
      let with_rest patterns =
        List.map
          (fun (pattern, bound) ->
            let tail = List.map fst rest in
            (pattern :: tail, bound @ List.concat_map snd rest))
          patterns
      in
      match pick state (if arity.(f) = 2 then 5 else 3) with
      | 0 -> with_rest [ ("x", [ "x" ]) ]
      | 1 -> with_rest [ ("zero", []); ("(suc x)", [ "x" ]) ]
      | 2 ->
          with_rest
            [ ("zero", []); ("(suc zero)", []); ("(suc (suc x))", [ "x" ]) ]
      | 3 -> [ ([ "x"; "zero" ], [ "x" ]); ([ "x"; "(suc y)" ], [ "x"; "y" ]) ]
      | _ ->
          [
            ([ "zero"; "y" ], [ "y" ]);
            ([ "(suc x)"; "zero" ], [ "x" ]);
            ([ "(suc x)"; "(suc y)" ], [ "x"; "y" ]);
          ]
    in
    let rec expression bound depth =
      let variable () =
        match bound with
        | [] -> "zero"
        | _ -> List.nth bound (pick state (List.length bound))
      in
      if depth = 0 then match pick state 4 with 0 -> "zero" | _ -> variable ()
      else
        match pick state 8 with
        | 0 -> variable ()
        | 1 -> "zero"
        | 2 -> "(suc " ^ expression bound (depth - 1) ^ ")"
        | 3 ->
            "("
            ^ expression bound (depth - 1)
            ^ " + "
            ^ expression bound (depth - 1)
            ^ ")"
        | _ ->
            let g = pick state functions in
            (* Mostly pattern variables, so that many calls decrease. *)
            let argument () =
              match pick state 10 with
              | 0 | 1 | 2 | 3 | 4 | 5 -> variable ()
              | 6 -> "zero"
              | 7 -> "(suc " ^ variable () ^ ")"
              | _ -> expression bound (depth - 1)
            in
            let arguments = List.init arity.(g) (fun _ -> argument ()) in
            "(f" ^ string_of_int g ^ " " ^ String.concat " " arguments ^ ")"
    in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    let mutual = pick state 2 = 0 in
    let indent = if mutual then "  " else "" in
    if mutual then add "mutual\n";
    let signature f =
      Printf.sprintf "%sf%d : %sℕ\n" indent f
        (String.concat "" (List.init arity.(f) (fun _ -> "ℕ → ")))
    in
    if not mutual then
      for f = 0 to functions - 1 do
        add (signature f)
      done;
    for f = 0 to functions - 1 do
      if mutual then add (signature f);
      let rec clauses = function
        | [] -> ()
        | (patterns, bound) :: rest ->
            add
              (Printf.sprintf "%sf%d %s = %s\n" indent f
                 (String.concat " " patterns)
                 (expression bound (1 + pick state 3)));
            clauses rest
      in
      clauses (shapes f)
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ body
  in
  (* [A]ccepted, rejected for [T]ermination, or rejected for an [O]ther
     reason. *)
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error (diagnostic : Check.diagnostic) ->
        if Test.contains diagnostic.message "termination checking failed" then
          'T'
        else 'O'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "T%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 1,500 cases from seed 1, in order:
     [A]ccepted or rejected for [T]ermination. No case is rejected for another
     reason. *)
  let agda =
    "TTATATATTTTTATTTATTTTTATTTTTATTTTTATATTTTTTTTTTATAATTTAAAATTATTTATATAATATTATTTAATTTATTTAATATTTTTATATTTTTATATTATAAATATTTTATAATTTATTTTTAAATTATTATATTAATTTTATATTTTTTTTTTTTTTTATTTATTTTTTATTATTTTTTTTTTTATATATTTTAAATTATTTTTTTATTTTATTTTTATTTTTATTATTTAATAAAATTATTATATTTATTATATATAAAATATTTTATTATAAATAATAATTAAAAAATTTTTTTAAATTAATTATTAATATATATTATTTTTAAATAATAATTATAATTATTTTTTTTTTATTATTTTTTTTATATTATTTTATTTTTATTTTATTATTTTTTATATATATATATTTTTATATATATATTTAATTAATTATTTTTTTATTTTATTTTTTATATAATAAATAATTATATTTTTTTTTAAATTTTTTTTTTTTTTTTATTTAATATTTTTAATATTTTAATTATTTTTAATTTTTATTTTTATATTATAAATTATTAAATTAATTTATATTATTTATTTTAATTTTTATATAAAAAATTTTTTTTTTTTTTTAATAAATTAATTTATTTTTTTTTTTTATTTTATTTTTTTTAATATTTTTTATAATAATTTTATAATTTTTTTATTTTTATATTTTTTTTTTTTATAAATAATTTTTTATTTTTTAATTTTTTATTTTAATATATTTTAATTTTTTATTTATATTTTAATTTTATAATTATATTTTTTTAATATTATTTTTATAAAATTTATATTTAATTATAATATAAATTAAAAATTTTTTATTTTTTATAATATTATATTATTAAATTTATTTTATATATTTTTATTTTTTTATTTTTTTTTATAATAAATAATTATTTATTTTATTTTTTATATATTATTTTTAATTTTATTTTATATATTAATTATTATTTTATTTAATATTTTTATTTTTTTTATTTTTATATATAATTTTTTTATTTTATATTTTTAATTTTTAATAAATTATAATTTATATATTTTTTAATTTTTAATTTTTTTATTTTTTATAAATATTTTTTTTTAAAATATTATTTATTATTTTATTTTTTTAATTTTTTATAAATATTTATTTTTTTTAATTTTTAATTTATTTTATTTTATAATTTTTTTTTTTTTAATTTTTTATAATATTTTTTATTTTTAATTATATTATTAATATTTATTTATTATTTATTTTTTAAATTTATAAATTTTTTTATTTATATTATATTTTTTTATTATTATTATTTATTAAATTATTTTTAAAAATTTTTATATTTTTAATTTTTTTTTATATTTTAATTAATTTTATATTTTTTTTATATTATAATATTATATATTTAAATTATTTTTATATTTTATTTTAAATTATTTTTAATTTATATATTATTTTATAATATTTTTTATTTTTTTTTTTATTTTTAT"
  in
  (* Cases agx decides differently: none. *)
  let accepted_by_agx = [] and rejected_by_agx = [] in
  it "should decide generated call graphs as pinned Agda does" (fun () ->
      let cases = cases 1 1500 in
      Test.equal_string ~expected:"e5c2ecc59d0598828a979aa6024ed7b1"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      (* The cases where agx differs from Agda, by the verdict agx gives. *)
      let differing verdict =
        List.concat
          (List.mapi
             (fun i (name, body) ->
               let actual = verdict name body in
               if actual <> agda.[i] then [ (i, actual, body) ] else [])
             cases)
      in
      let found = differing verdict in
      let indices wanted =
        List.filter_map
          (fun (i, actual, _) -> if actual = wanted then Some i else None)
          found
      in
      let show list = String.concat "; " (List.map string_of_int list) in
      if
        indices 'A' <> accepted_by_agx
        || indices 'T' <> rejected_by_agx
        || List.length found
           <> List.length accepted_by_agx + List.length rejected_by_agx
      then
        Test.failf
          "agx now accepts [%s] and rejects [%s] against Agda; the first case:\n\
           %s"
          (show (indices 'A'))
          (show (indices 'T'))
          (match found with (_, _, body) :: _ -> body | [] -> ""));
  match Sys.getenv_opt "AGX_TERMINATION_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_TERMINATION_SEED") in
          let count = int_of_string (Sys.getenv "AGX_TERMINATION_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None -> ()
