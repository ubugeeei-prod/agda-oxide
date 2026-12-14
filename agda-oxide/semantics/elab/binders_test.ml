let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "binders" @@ fun it ->
  it "should project a matchable record without assuming eta" (fun () ->
      let source directive =
        Printf.sprintf
          {|
open import Agda.Builtin.Bool using (Bool)
open import Agda.Builtin.Equality using (_≡_; refl)
record R : Set where
  no-eta-equality
  %s
  constructor mk
  field b : Bool
get : R → Bool
get = λ (mk x) → x
|}
          directive
      in
      let matching = source "pattern" in
      accepts ~bare:true
        (matching
       ^ {|
project : (r : R) → get r ≡ R.b r
project r = refl
local : R → Bool
local r = let mk x = r in x
|}
        );
      rejects ~bare:true (source "") "a pattern binder needs";
      rejects ~bare:true
        (matching ^ {|
rebuild : (r : R) → mk (get r) ≡ r
rebuild r = refl
|})
        "!=<");
  it "should infer the types of untyped irrelevant binders" (fun () ->
      let declarations = {|
At : .(n : ℕ) → Set
At n = ℕ
|} in
      accepts
        (declarations
       ^ {|
forget : ∀ .{n} → .(p : At n) → ℕ
forget {n} p = 3

checked : forget {0} 2 ≡ 3
checked = refl

both : ∀ .(m n) .{{k}} → .(p : At m) .(q : At n) .(r : At k) → ℕ
both m n {{k}} p q r = 7

constant : .(n : ℕ) → ℕ
constant = λ .n → 7
|}
        );
      rejects
        (declarations ^ {|
leak : ∀ .{n} → .(p : At n) → ℕ
leak {n} p = n
|})
        "n is irrelevant");
  it "should keep binder projections visible in an abstract signature"
    (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let source block =
        {|
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
  constructor pair
  field first second : Nat
open Pair using (first; second)
data Tagged (f : Pair → Nat) : Set where
  tag : Tagged f
|}
        ^ block ^ {|
  original : Tagged (λ (pair x y) → x)
  original = tag
|}
      in
      let check body = accepts ~bare:true ~options body in
      let reject body = rejects ~bare:true ~options body in
      let abstract = source "abstract" in
      let test = "test : Tagged first\ntest = original\n" in
      let leak = "bad : original ≡ tag\nbad = refl\n" in
      check (abstract ^ test);
      check (source "opaque" ^ test);
      reject (abstract ^ "test : Tagged second\ntest = original\n") "!=<";
      reject (abstract ^ test ^ leak) "!=<";
      reject (source "opaque" ^ test ^ leak) "!=<";
      reject (abstract ^ "bad : Nat\nbad = x\n") "not in scope: x";
      reject
        (abstract
       ^ "  hidden : Nat\n  hidden = zero\nbad : hidden ≡ zero\nbad = refl\n")
        "!=<");
  it
    "should project nested patterns and dependent binders across abstract \
     blocks" (fun () ->
      let options = "{-# OPTIONS --without-K #-}\n" in
      let source =
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Equality using (_≡_; refl)
record Pair : Set where
  constructor pair
  field first second : Nat
open Pair using (first; second)
record Triple : Set where
  constructor triple
  field one : Nat
        rest : Pair
open Triple using (rest)
data Apply (f : Triple → Nat) : Set where
  make : Apply f
abstract
  original : Apply (λ (triple a (pair b c)) → c)
  original = make
  same : ((pair x y) : Pair) → x ≡ x
  same p = refl
|}
      in
      let result =
        {|
test : Apply (λ t → second (rest t))
test = original
use : (p : Pair) → first p ≡ first p
use = same
|}
      in
      accepts ~bare:true ~options (source ^ result);
      rejects ~bare:true ~options
        (source ^ "bad : (p : Pair) → second p ≡ second p\nbad = same\n")
        "!=<";
      rejects ~bare:true ~options
        (source ^ "bad : Apply (λ t → first (rest t))\nbad = original\n")
        "!=<");
  let sigma = "open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)\n" in
  it "should ensure that a binder may take a record apart" (fun () ->
      (* The names of the pattern stand for the projections in the rest of the
     type. *)
      accepts
        (sigma
       ^ {|
second : {A : Set} {B : A → Set} → ((a , b) : Σ A B) → B a
second (x , y) = y
use : second {B = λ _ → ℕ} (1 , 2) ≡ 2
use = refl
sum : ((m , n) : Σ ℕ (λ _ → ℕ)) → Σ ℕ (λ k → k ≡ m + n)
sum (m , n) = m + n , refl
nested : ((a , (b , c)) : Σ ℕ (λ _ → Σ ℕ (λ _ → ℕ))) → a + b + c ≡ c + b + a → ℕ
nested (a , (b , c)) eq = a
|}
        );
      (* They shadow variables of the same name. *)
      accepts
        (sigma
       ^ {|
open import Agda.Primitive using (Level)
f : {a : Level} {A : Set a} {B : A → Set a} → ((a , b) : Σ A B) → B a
f (x , y) = y
|}
        );
      (* And they are gone after the type. *)
      rejects
        (sigma ^ "g : ((m , n) : Σ ℕ (λ _ → ℕ)) → ℕ\ng p = m\n")
        "not in scope: m";
      (* Only a record with eta is its constructor applied to its projections. *)
      rejects "g : ((suc n) : ℕ) → n ≡ n\ng m = refl\n"
        "a pattern binder needs the constructor of a record with eta";
      rejects
        (sigma ^ "g : ((a , b , c) : Σ ℕ (λ _ → ℕ)) → ℕ\ng p = 0\n")
        "a pattern binder needs the constructor of a record with eta");
  it "should ensure that a let may take a record apart" (fun () ->
      let product = sigma ^ "_×_ : Set → Set → Set\nA × B = Σ A (λ _ → B)\n" in
      accepts
        (product
       ^ {|
sum : ℕ × (ℕ × ℕ) → ℕ
sum p = let a , b , c = p in a + b + c
t : sum (1 , (2 , 3)) ≡ 6
t = refl
swap : ℕ × ℕ → ℕ × ℕ
swap p = let (a , b) = p in b , a
u : swap (1 , 2) ≡ (2 , 1)
u = refl
-- The value need not be a variable, and later bindings see the names.
both : ℕ → ℕ
both n = let x , y = (n , suc n)
             z = x + y
         in z
v : both 2 ≡ 5
v = refl
consecutive : ℕ × (ℕ × ℕ) → ℕ
consecutive p = let a , rest = p
                    b , c    = rest
                in a + b + c
w : consecutive (1 , (2 , 3)) ≡ 6
w = refl
|}
        );
      (* Only a pattern that cannot fail is a binding, *)
      rejects "bad : ℕ → ℕ\nbad n = let suc m = n in m\n"
        "a pattern binder needs the constructor of a record with eta";
      (* and only in a let. *)
      rejects
        (product ^ "bad : ℕ × ℕ → ℕ\nbad p = a\n  where\n  a , b = p\n")
        "missing type signature for _,_");
  it "should destructure consecutive let patterns through a synonym" (fun () ->
      let product =
        {|
open import Agda.Builtin.Sigma using (Σ) renaming (_,_ to pair)
infixr 3 _,_
pattern _,_ x y = pair x y
_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)
|}
      in
      let sum =
        product
        ^ {|
sum : ℕ × (ℕ × ℕ) → ℕ
sum p =
  let (x , y , _) = p
      (a , b , _) = (y , x , 0)
  in a + b
|}
      in
      accepts (sum ^ "ok : sum (1 , 2 , 3) ≡ 3\nok = refl\n");
      rejects (sum ^ "bad : sum (1 , 2 , 3) ≡ 4\nbad = refl\n") "!=<";
      rejects
        (product ^ "bad : ℕ × ℕ → ℕ\nbad p = let (x , x) = p in x\n")
        "repeated pattern variable";
      rejects
        (product ^ "bad : ℕ × ℕ → ℕ\nbad p = x\n  where\n  x , y = p\n")
        "missing type signature for _,_");
  it "should let a bare local name shadow a pattern synonym" (fun () ->
      accepts
        {|
pattern z = zero
local : ℕ → ℕ
local n = let z = n in z
ok : local 3 ≡ 3
ok = refl
|});
  it "should reject refutable let patterns after expanding synonyms" (fun () ->
      let error =
        "a pattern binder needs the constructor of a record with eta"
      in
      rejects
        "pattern next x = suc x\nbad : ℕ → ℕ\nbad n = let next x = n in x\n"
        error;
      rejects
        {|
record R : Set where
  no-eta-equality
  constructor mk
  field value : ℕ
pattern wrap x = mk x
bad : R → ℕ
bad r = let wrap x = r in x
|}
        error);
  it "should bind selected record fields in the rest of a let" (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source =
        {|
open import Agda.Builtin.Nat
record R : Set where
  field from to : Nat
|}
      in
      accepts ~bare:true ~options
        (source
       ^ {|
open import Agda.Builtin.Equality
pick : R → Nat
pick r = let record { from = from } = r in from
first : pick (record { to = 2 ; from = 1 }) ≡ 1
first = refl
both : R → Nat
both r = let s = r
             record { to = x ; from = y } = s
             record { from = x } = s
         in x + y
twice : both (record { to = 2 ; from = 1 }) ≡ 2
twice = refl
record Outer : Set where
  field inner : R
read : Outer → Nat
read outer = let record { inner = record { from = x } } = outer in x
|}
        );
      let reject pattern body =
        rejects ~bare:true ~options
          (source ^ "test : R → Nat\ntest r = let record { " ^ pattern
         ^ " } = r in " ^ body ^ "\n")
      in
      reject "from = x ; to = x" "x" "repeated pattern variable: x";
      reject "from = x ; from = y" "x" "duplicate record field";
      reject "unknown = x" "x" "no record in scope";
      reject "from = zero" "zero" "record with eta";
      reject "to = _" "from" "not in scope: from";
      reject "to = f x" "zero" "only a constructor";
      rejects ~bare:true ~options
        (source
       ^ "test : R → Nat\ntest r = x where\n  record { from = x } = r\n")
        "expected a function clause");
  it "should introduce the hidden index before the record pattern let"
    (fun () ->
      let options = "{-# OPTIONS --safe #-}\n" in
      let source =
        {|
record Maps (A B : Set) : Set where
  field to : A → B
module M (X : Set) (P Q : X → Set) where
  transfer : ({x : X} → Maps (P x) (Q x)) → ({x : X} → P x) → {x : X} → Q x
  transfer h = λ f → let record { to = g } = h in |}
      in
      accepts ~bare:true ~options (source ^ "g f\n");
      rejects ~bare:true ~options (source ^ "λ {x} → g f\n") "a lambda cannot";
      rejects ~bare:true ~options
        {|
record Maps (A B : Set) : Set where
  field to : A → B
unused : {X : Set} {P Q : X → Set} → ({x : X} → Maps (P x) (Q x)) → Set₁
unused h = let record { to = g } = h in Set
|}
        "unsolved metavariable");
  let boxes =
    {|
record Box : Set where
  constructor box
  field value : ℕ
Alias : Set
Alias = Box
record Wrap : Set where
  constructor wrap
  field .payload : Alias
|}
  in
  it
    "should reject a nested constructor on an irrelevant field before \
     projecting it" (fun () ->
      rejects
        (boxes ^ "f : Wrap → ℕ\nf x = let wrap (box k) = x in 0\n")
        "cannot match on an irrelevant argument";
      rejects
        (boxes ^ "f : Wrap → ℕ\nf = λ (wrap (box k)) → 0\n")
        "cannot match on an irrelevant argument";
      rejects
        (boxes ^ "f : ((wrap (box k)) : Wrap) → ℕ\nf x = 0\n")
        "cannot match on an irrelevant argument";
      rejects
        (boxes
       ^ "ignore : .ℕ → ℕ\n\
          ignore n = 0\n\
          f : Wrap → ℕ\n\
          f x = ignore (let wrap (box k) = x in k)\n")
        "cannot match on an irrelevant argument";
      accepts
        (boxes
       ^ {|
record Visible : Set where
  constructor visible
  field payload : Alias
f : Visible → ℕ
f x = let visible (box k) = x in k
example : f (visible (box 3)) ≡ 3
example = refl
|}
        ));
  it "should preserve the relevance of fields named in lambda patterns"
    (fun () ->
      accepts
        (boxes
       ^ {|
ignore : .Box → ℕ
ignore _ = 42
pass : Wrap → Wrap
pass = λ (wrap p) → wrap p
consume : Wrap → ℕ
consume = λ (wrap p) → ignore p
result : consume (pass (wrap (box 0))) ≡ 42
result = refl
|}
        );
      List.iter
        (fun body -> rejects (boxes ^ body) "p is declared irrelevant")
        [
          "leak : Wrap → Box\nleak = λ (wrap p) → p\n";
          ".leak : Wrap → Box\nleak = λ (wrap p) → p\n";
          "leak : Wrap → Box\nleak = λ (wrap p) → let x = p in x\n";
        ]);
  it "should distinguish captured evidence from fresh lambda fields" (fun () ->
      let source =
        boxes
        ^ {|
discard : .(Wrap → Box) → ℕ
discard _ = 42
erase : .Box → Box
erase _ = box 0
|}
      in
      accepts
        (source
       ^ {|
good : ℕ
good = discard (λ (wrap p) → erase p)
captured : Wrap → Box
captured = λ (wrap p) →
  let .copy : Box
      copy = p
  in erase copy
|}
        );
      rejects
        (source ^ "bad : ℕ\nbad = discard (λ (wrap p) → p)\n")
        "p is declared irrelevant";
      rejects
        (source
       ^ {|
bad : Wrap → Box
bad = λ (wrap p) →
  let .copy : Box
      copy = p
  in p
|}
        )
        "p is declared irrelevant";
      rejects
        (source
       ^ {|
bad : ℕ
bad = let .copy : Wrap → Box
          copy = λ (wrap p) → p
      in 0
|}
        )
        "p is declared irrelevant");
  it "should preserve the relevance of names bound by let patterns" (fun () ->
      accepts
        (boxes
       ^ {|
ignore : .Box → ℕ
ignore p = 0
ok : Wrap → ℕ
ok x = let wrap p = x in ignore p
unused : Wrap → ℕ
unused x = let wrap _ = x in 0
|}
        );
      rejects
        (boxes ^ "leak : Wrap → Box\nleak x = let wrap p = x in p\n")
        "p is declared irrelevant");
  it "should distinguish naming a proof from splitting an irrelevant proof"
    (fun () ->
      let options = "{-# OPTIONS --prop #-}\n" in
      let declarations =
        {|
postulate P : Prop
record Proof : Prop where
  constructor proof
  field witness : P
record Wrap : Set where
  constructor wrap
  field .payload : Proof
|}
      in
      accepts ~options
        (declarations ^ "f : Wrap → Proof\nf x = let wrap p = x in p\n");
      rejects ~options
        (declarations ^ "f : Wrap → ℕ\nf x = let wrap (proof k) = x in 0\n")
        "cannot match on an irrelevant argument");
  it
    "should ensure that a pattern binder may name the whole and stand in a \
     module telescope" (fun () ->
      let product = sigma ^ "_×_ : Set → Set → Set\nA × B = Σ A (λ _ → B)\n" in
      accepts
        (product
       ^ {|
f : (p@(a , b) : ℕ × ℕ) → a + b ≡ fst p + snd p
f q = refl
module M (p@(a , b) : ℕ × ℕ) where
  sum : ℕ
  sum = a + b
  whole : ℕ × ℕ
  whole = p
module N ((a , b) : ℕ × ℕ) where
  second : ℕ
  second = b
t₁ : M.sum (1 , 2) ≡ 3
t₁ = refl
t₂ : M.whole (1 , 2) ≡ (1 , 2)
t₂ = refl
t₃ : N.second (1 , 2) ≡ 2
t₃ = refl
|}
        );
      (* The names of the pattern are known inside the module only, and are not
     among what it exports. *)
      rejects
        (product
       ^ "module M (p@(a , b) : ℕ × ℕ) where\n\
         \  sum : ℕ\n\
         \  sum = a + b\n\
          leak : ℕ\n\
          leak = a\n")
        "not in scope: a";
      rejects
        (product
       ^ "module M (p@(a , b) : ℕ × ℕ) where\n\
         \  sum : ℕ\n\
         \  sum = a + b\n\
          x : ℕ\n\
          x = M.a (1 , 2)\n")
        "not in scope: M.a");
  it "should reject binder patterns that are not complete constructors"
    (fun () ->
      let pair =
        "record Pair : Set where\n\
        \  constructor mk\n\
        \  field\n\
        \    first second : ℕ\n"
      in
      rejects
        (pair ^ "f : Pair → ℕ\nf p = let (mk a) = p in a\n")
        "too few arguments in a constructor pattern";
      rejects
        (pair ^ "f : Pair → ℕ\nf p = let (mk 1 b) = p in b\n")
        "a pattern binder needs the constructor of a record with eta");
  it "should read a binder pattern as a clause pattern" (fun () ->
      let has =
        {|
record Has : Set where
  constructor has
  field
    {d} : ℕ
    .{{same}} : d ≡ d
    x : ℕ
pattern h {d} x = has {d = d} x
|}
      in
      (* A synonym, a hidden field given by name, and hidden fields left
         out. *)
      accepts
        (has
       ^ {|
f : Has → ℕ
f = λ (h {d} x) → d + x
g : Has → ℕ
g = λ (has y) → y
k : f (has {d = 2} {{refl}} 3) ≡ 5
k = refl
|}
        );
      accepts (has ^ "f : Has → ℕ\nf = λ (has {{s}} y) → y\n"));
  it "should make the instance fields of a lambda binder candidates" (fun () ->
      let records =
        {|
record NZ (n : ℕ) : Set where
  field ok : ℕ
record Irr : Set where
  constructor irr
  field
    {d} : ℕ
    .{{same}} : NZ d
    x : ℕ
record Rel : Set where
  constructor rel
  field
    {d} : ℕ
    {{same}} : NZ d
    x : ℕ
erased : ∀ {n} → .{{NZ n}} → ℕ
erased = 0
needed : ∀ {n} → {{NZ n}} → ℕ
needed {{z}} = NZ.ok z
|}
      in
      accepts
        (records
       ^ {|
f : Irr → ℕ
f = λ (irr {d} x) → erased {d}
g : Rel → ℕ
g = λ (rel {d} x) → needed {d}
seven : g (rel {d = 0} {{record { ok = 7 }}} 1) ≡ 7
seven = refl
|}
        );
      (* An irrelevant field cannot give a relevant instance. *)
      rejects
        (records ^ "bad : Irr → ℕ\nbad = λ (irr {d} x) → needed {d}\n")
        "No instance of type";
      rejects
        (records ^ "bad : Irr → ℕ\nbad = λ (irr {d} {{z}} x) → needed {d}\n")
        "No instance of type")

(* Generated implicit-argument insertion and named arguments, compared with
   pinned Agda 2.8.0. *)
let () =
  describe "implicit argument differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     wrong or unknown name, a hidden argument of the wrong type or in the
     wrong place, or one hidden binder too many. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let t ?(type_ = "ℕ") body =
        add (Printf.sprintf "t%d : %s\nt%d = %s\n" d type_ d body)
      in
      match pick state 20 with
      | 0 -> t (Printf.sprintf "id' {%s} 3" (pick2 "ℕ" "Bool"))
      | 1 -> t (Printf.sprintf "const' {B = %s} 1 true" (pick2 "Bool" "ℕ"))
      | 2 -> t (Printf.sprintf "const' {%s = Bool} 1 true" (pick2 "B" "C"))
      | 3 -> t "const' {B = Bool} {A = ℕ} 1 true"
      | 4 ->
          t
            (Printf.sprintf "k3 %s{%s = 2} {c = 1}"
               (if pick state 2 = 0 then "{a = 1} " else "{_} ")
               (pick2 "b" "d"))
      | 5 -> t (Printf.sprintf "useVec (λ {%s} v → k)" (pick2 "n = k" "m = k"))
      | 6 ->
          add
            (Printf.sprintf "g%d : {n : ℕ} → Vec ℕ n → ℕ\ng%d {%s} _ = k\n" d d
               (pick2 "n = k" "m = k"))
      | 7 -> t (pick2 "h 1 {2}" "h {2} 1")
      | 8 -> t ~type_:"{A : Set} → A → A" (pick2 "λ x → x" "λ {A} {B} x → x")
      | 9 ->
          t ~type_:"Vec ℕ 2" (Printf.sprintf "replicate %s 0" (pick2 "_" "3"))
      | 10 ->
          t ~type_:"Vec ℕ 1"
            (Printf.sprintf "cons {_} {%s} 5 nil" (pick2 "0" "1"))
      | 11 ->
          t ~type_:"Vec ℕ 1"
            (Printf.sprintf "cons {%s = 0} 5 nil" (pick2 "n" "m"))
      | 12 -> t (Printf.sprintf "head (cons 1 %s)" (pick2 "nil" "(cons 2 nil)"))
      | 13 -> t (pick2 "useId id'" "useId (λ x → x + 1)")
      | 14 -> t (Printf.sprintf "id' {A = %s} 3" (pick2 "ℕ" "Bool"))
      | 15 ->
          add
            (Printf.sprintf "g%d : {n : ℕ} → ℕ\ng%d %s = 0\n" d d
               (pick2 "{_}" "{_} {_}"))
      | 16 ->
          t
            (Printf.sprintf "(λ {A : Set} (x : A) → x) {%s} 3"
               (pick2 "ℕ" "Bool"))
      | 17 ->
          t ~type_:"{n : ℕ} → Vec ℕ n → ℕ" (pick2 "λ {n} _ → n" "λ _ {n} → n")
      | 18 ->
          t
            (Printf.sprintf "len {n = %s} (cons 1 (cons 2 nil))" (pick2 "2" "1"))
      | _ ->
          t ~type_:"Vec ℕ 2"
            (Printf.sprintf "map' {B = ℕ} suc (cons 1 (cons 2 %s))"
               (pick2 "nil" "(cons 3 nil)"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data Vec (A : Set) : ℕ → Set where\n\
      \  nil : Vec A zero\n\
      \  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
       id' : {A : Set} → A → A\n\
       id' x = x\n\
       const' : {A B : Set} → A → B → A\n\
       const' a _ = a\n\
       k3 : {a b c : ℕ} → ℕ\n\
       k3 {a} {b} {c} = a + b + c\n\
       useVec : ({n : ℕ} → Vec ℕ n → ℕ) → ℕ\n\
       useVec f = f (cons 1 nil)\n\
       h : ℕ → {n : ℕ} → ℕ\n\
       h x {n} = x + n\n\
       replicate : {A : Set} (n : ℕ) → A → Vec A n\n\
       replicate zero _ = nil\n\
       replicate (suc n) x = cons x (replicate n x)\n\
       head : {A : Set} {n : ℕ} → Vec A (suc n) → A\n\
       head (cons x _) = x\n\
       useId : ({A : Set} → A → A) → ℕ\n\
       useId f = f 3\n\
       len : {A : Set} {n : ℕ} → Vec A n → ℕ\n\
       len {n = n} _ = n\n\
       map' : {A B : Set} {n : ℕ} → (A → B) → Vec A n → Vec B n\n\
       map' f nil = nil\n\
       map' f (cons x xs) = cons (f x) (map' f xs)\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "I%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_IMPLICIT_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_IMPLICIT_SEED") in
          let count = int_of_string (Sys.getenv "AGX_IMPLICIT_COUNT") in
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
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. agx agrees on every case. *)
      let agda =
        "RRRRRAARAARARAAARARARRARRARARRRARRRRRRRRRARAAAARRRRRAARRRRRARRAARRARRAARARRARRARARRARAARARRRRARARRRARARRRAARRARRARARAARAAAAAAARARAARAARRRRRARARARRRAAARAAARRARAARAARRRARARARARRRAARAARRRRARAARAARARARARRRRAAARARRARRRRARRRARRRARRRARAAARRRARAAAARRRAAARARAAARRRARRRRRRRARRRRARRARRARAAAARARRRRRRARARRRARRARAAAAAAARRRRAAARAAARARAAAAARRRRRAAAAAARRARARRARRRARRRARAAAARAARARAAAARAARAAARAAAARARRRAARRAARRARRRRRARRARRRRRARRRRRRAAARRRRRAARRARAARRRARRRRARAAAAARRRRAAAARRRRRRAAARARARRARRRRRRAARARAARARRRAARRAAARAAARARRARRAAARRAAAARARRRAARAAAARARARARRAAAAARRAAARARRRARARAAARRRAARRRRRRRRRAARARRRAAARRAAAAARAARRRAAARRAAARAARRAARRRRAARARARRRRRAARAARRRARAARRARRRRRRRRARRRAAAAARAAARAAAARRAAARRAARRAARAARRARRARAARRRRRRARRRRAARRARRRAARRAAARRARRARAAAAARRRARRAAAAARARRAARARRRARARRAAAAAARAARRAAAARRRRARAAAAAARRRRAAARRRRAAAARRAARARRARARARRRRRRRAARAAARAAAAARARARRRRARARRRRRARRAARRRAARRRAARRRRRARRARRARRARRRRARAAARARAARARRRRAAAARRAARAAARRRRRARRARRRRAARAAAARAARRRAARARARAARRRARAARRARRRRRARAAARRARAARAAAARAARARRRRRARAARAARARRARRAAARARRRRARRRARAARARRARAAAARRRRARRRRRRAAARRARARAARARRRRRRRAARRARAARAAARAARARAAAAARRRAARARAARARRRRARRRRRRARRRRAAARRRRARRRRAAAAARRRAAARRARARRRAARRAAARARRARRRAAARRAAARRRRAAAARARAAAARRAAARAARRAARARRARRAARAARRRRARARRRAAARRARRRARRRRRRRRAARARAAAAARRRARRRAARRRAARRRRRARRRAARRARARRRAARRAAAARARAAARARRRARARRAARAARRAARRARRRAARAAARRARARAAARARRRARARRRARRAARARAAARARAAARRAARRAARRAARRRAAAAAAARRAARRARRRRRAARAARAARAAAAARARRRRRRAAARRRRARAARARRAARARRAARAARARRRARRARARRRARAARARRARARRRARAARARARRAARARARRAARRRAARAARRRARARRAARARARRAAAAAARARARRARRRARRRAARRARAARAARRRAAARRARRRRAAARRRAARAARRARARRRRARRARRAARAAARAARAAARAAAARRARRRRRRRARRRAARARRARARRRRRRRRRAAARRRARRRRARRARARRARRRRRARARRARARARARRRRARRRRARAARRRRRARAARAARAAARAARRRRRRRAARARAAARAAARRRARARRARRARRRARAARARRAARRAARARRRARAAAARAAAAARAAAARAAARARARRAAAAARRRRRRRRARARAAAAAARARRRARARRRRRARARARRRRRAARARRRAAARRARRRRRAAARAARAAAARARAAARRARRRARRRRRARRARARAAAARAARRARAARRRRARRAAAARRAAAAARRARRAARRAARAARRAAAARAAAAARRARRAAARARRARRARAARRRRRAARARARARRAARRRRAAARRAARRARRRRAARRARARAAAAAAAARRARARRRRRRRRRARRAAARARRRRRRRARAARRRRRRRRARRRRAAAAAARRARAAARAAARARAAARAAAARARRAAARRRARAAARRARAAAAAAAARARAAAAAARRARAAARARRAARRRRRRAAARARAARRRARARRAAAARAAAARAARRRRRRRRAARRRRAARARAARAARARARARARRRARRAARRRRRRRRAAAAAAAARRARRAAARRRRAARARAAARAAARRAARRRARARRRARRRARAAAAARRARARAAARRARRARRARRRRAARRRRAAAARAAARARRARAAARRRAAARARAARRAARRAAAARARRRAAARAAARAARRARAAARAAAAARAAAARRRRARRRRARARRRRAAAARARARAARRAAAAARARARAARARRARARRAARRRARRRRRARRAAARRAARAARARAARRRAARRRAAARARRRARRARRRRRRAARAAARRRAAARARRRRAAARRRRRRRAARARRAARARARARARARARAARAAAAAARAARARARRRRARRRARAARAARARARRAAARARRAARAARAARAAARRRRRRARRARARAAARARRAAARARRRAARRRAARARAARRRARARARRARARRARRRARRARAAAAAAARAAAAARRRRRARARARARRARRARAARRAAARRRARARRRRARAAAARAARAAAARRAARAAAAAAARARRRARAARRAARAARRRARARARRAAARRRARAARRRAARRAAAARAAAAAARARRAARARRRRAAAAARAARAAARRRRARARRAARRARRRRARAARARAAAARRAAAARRRARRAAARRRAAAAAARRAAAARRRARARARRRRARARARARRRARRARARARARRRRRAAAAARARRARRRAARAAARAAAARAARRRARRARRAAARRAARARRARRAARRRRAAARARAAARARAARAAAARARAAARRARRRRARAARRRRARRAARRAARAARRARAAAA"
      in
      it "should insert and name implicit arguments as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"d6e26ababe8ed3b927f398d7c0a9ef9d"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "I%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
