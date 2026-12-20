let accepts, rejects = Source_cases.(accepts, rejects)

let register_instances ~without_k it =
  it "should respect reflected visibility inside an instance block" (fun () ->
      let source visibility result =
        {|
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Reflection using (Arg; arg; arg-info; instance′; visible; modality; relevant; quantity-ω; bindTC; quoteTC; declareDef; defineFun; clause; lit; nat)
wrap : {A : Set} → A → Arg A
wrap = arg (arg-info |}
        ^ visibility
        ^ {| (modality relevant quantity-ω))
instance
  unquoteDecl generated = bindTC (quoteTC Nat) λ t →
    bindTC (declareDef (wrap generated) t) λ _ →
    defineFun generated (clause [] [] (lit (nat 7)) ∷ [])
choose : {{n : Nat}} → Nat
choose {{n}} = n
ok : choose ≡ |}
        ^ result ^ {|
ok = refl
|}
      in
      accepts ~bare:true (source "instance′" "7");
      rejects ~bare:true (source "instance′" "8") "!=<";
      rejects ~bare:true (source "visible" "7") "No instance of type");
  it "should keep opaque instances sealed with overlap pragmas" (fun () ->
      let check visibility =
        let source pragma =
          Printf.sprintf
            {|instance opaque%s
  selected : ℕ
  selected = zero
  {-# %s selected #-}
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
law : read ≡ selected
law = refl
|}
            visibility pragma
        in
        List.iter
          (fun p -> accepts ~options:without_k (source p))
          [ "INCOHERENT"; "OVERLAPPING"; "OVERLAPPABLE"; "OVERLAPS" ];
        let reject = rejects ~options:without_k in
        reject (source "INCOHERENT" ^ "bad : read ≡ zero\nbad = refl\n") "!=";
        reject (source "INLINE") "this declaration in an instance block"
      in
      List.iter check [ ""; " private" ]);
  it "should stop instance marking at a module and resume after it" (fun () ->
      let read = "read : ⦃ ℕ ⦄ → ℕ\nread ⦃ n ⦄ = n\n" in
      accepts ~options:without_k
        (read
       ^ {|
pick : ⦃ Bool ⦄ → Bool
pick ⦃ b ⦄ = b
instance
  module _ where
    plain : ℕ
    plain = zero
    inferred = plain
  module _ where instance
    chosen : Bool
    chosen = true
  outer : ℕ
  outer = suc inferred
law : read ≡ suc zero
law = refl
nested : pick ≡ true
nested = refl
|}
        );
      let module_body body =
        read ^ "instance\n  marker : Bool\n  marker = true\n  module _ where\n"
        ^ body ^ "\nbad : ℕ\nbad = read\n"
      in
      List.iter
        (fun body ->
          rejects ~options:without_k (module_body body) "No instance of type")
        [ "    n : ℕ\n    n = zero"; "    n = zero" ];
      rejects ~options:without_k
        (module_body "    n : ℕ\n    n = true")
        "Bool !=< Nat");
  it "should respect private modules inside instance blocks" (fun () ->
      let source =
        {|
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
module Parent where
  instance
    private module Hidden where
      n : ℕ
      n = zero
    first : ℕ
    first = suc Hidden.n
law : read ≡ suc zero
law = refl
|}
      in
      accepts ~options:without_k source;
      rejects ~options:without_k
        (source ^ "bad : ℕ\nbad = Parent.Hidden.n\n")
        "not in scope: Parent.Hidden.n");
  it "should make an inferred instance available only to later siblings"
    (fun () ->
      let source =
        {|
read : ⦃ ℕ ⦄ → ℕ
read ⦃ n ⦄ = n
data Wrap : Set where
  wrap : ℕ → Wrap
instance
|}
      in
      let first = "  first = suc zero\n"
      and second = "  second = wrap read\n" in
      accepts ~options:without_k
        (source ^ first ^ second
       ^ "law : second ≡ wrap (suc zero)\nlaw = refl\n");
      rejects ~options:without_k (source ^ second ^ first) "No instance of type")

let register_sealing it =
  it "should ensure that blocks accept only what belongs in them" (fun () ->
      rejects "postulate\n  x : ℕ\n  x = 0\n"
        "only type signatures can be postulated";
      (* A private block in a postulate block keeps its names to the module,
         as pinned Agda 2.8.0 does. *)
      let hidden =
        "module M where\n  postulate\n    a : ℕ\n    private\n      b : ℕ\n"
      in
      accepts (hidden ^ "x : ℕ\nx = M.a\n");
      rejects (hidden ^ "x : ℕ\nx = M.b\n") "not in scope: M.b";
      rejects "postulate\n  private\n    x : ℕ\n    x = 0\n"
        "only type signatures can be postulated";
      rejects "variable\n  x = 0\n"
        "only type signatures can declare generalizable variables";
      rejects "field\n  x : ℕ\n" "a field block belongs in a record declaration";
      rejects "{x} : ℕ\n" "only record fields can be declared hidden";
      rejects "constructor c\n" "this directive belongs in a record declaration");
  it "should generalize fully typed functions under fatal warnings" (fun () ->
      let options =
        "{-# OPTIONS --erased-cubical -Werror -WnoUnsupportedIndexedMatch #-}\n"
      in
      let imports =
        "open import Agda.Primitive using (Level)\n\
         open import Agda.Primitive.Cubical using (I; i0)\n"
      in
      accepts ~bare:true ~options
        (imports
       ^ {|
private variable
  ℓ : I → Level
  F : (A : Set) → A → A
  u v : Level
  X : Set u
  P : X → Set v
  U : I → Set u
  S T : Set u → Set v
postulate
  at-zero : U i0 → U i0
  family : ∀ i → Set (ℓ i)
  section : (x : X) → P x
|}
        );
      let reject type_ =
        rejects ~bare:true ~options (imports ^ "variable F : " ^ type_ ^ "\n")
      in
      reject "I → i0" "is not a sort";
      reject "_ → Level" "CantGeneralizeOverSorts";
      reject "I → _" "CantGeneralizeOverSorts";
      let family = imports ^ "variable\n  u : Level\n  X : Set u\n  P : X → " in
      accepts ~bare:true ~options (family ^ "Set _\n");
      rejects ~bare:true ~options (family ^ "_\n") "CantGeneralizeOverSorts");
  let options =
    "{-# OPTIONS --safe --erased-cubical -Werror -WnoUnsupportedIndexedMatch #-}\n"
  in
  it "should locate the result sort beyond intervening function binders"
    (fun () ->
      let source signature =
        {|open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using (_≡_)
open import Agda.Builtin.Bool using (Bool)
private variable
  u v : Level
  A : Set u
  B : Set v
  f : |}
        ^ signature ^ "\n"
      in
      let check signature =
        accepts ~options ~bare:true
          (source signature ^ "hold : f ≡ f\nhold {f = f} i = f\n")
      in
      check "A → B";
      check "A → B → A";
      check "A → A → Bool";
      rejects ~options ~bare:true (source "_ → Bool") "CantGeneralizeOverSorts";
      rejects ~options ~bare:true (source "A → _") "CantGeneralizeOverSorts";
      rejects ~options ~bare:true (source "_ → B") "CantGeneralizeOverSorts");
  it "should distinguish a dependent family domain from an open sort" (fun () ->
      let source tail =
        {|open import Agda.Primitive using (Level)
private variable
  u v w : Level
  A : Set u
  B : A → Set v
  C : (a : A) → |}
        ^ tail ^ "\n"
      in
      accepts ~bare:true ~options
        (source
           {|B a → Set w
applyC : (a : A) (b : B a) → C a b → C a b
applyC _ _ x = x|});
      let reject tail =
        rejects ~bare:true ~options (source tail) "CantGeneralizeOverSorts"
      in
      reject "B a → _";
      reject "_ → Set w");
  it "should recognize the sorts of named points and their paths" (fun () ->
      let options =
        "{-# OPTIONS --safe --erased-cubical -Werror \
         -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source =
        {|open import Agda.Primitive using (Level)
open import Agda.Builtin.Cubical.Path using () renaming (_≡_ to _＝_)
private variable
  ℓ : Level
  A : Set ℓ
  x y : A
|}
      in
      let path = source ^ "  p : x ＝ y\n" in
      accepts ~bare:true ~options (path ^ "hold : p ＝ p\nhold {p = p} i = p\n");
      rejects ~bare:true ~options (source ^ "  p : _\n")
        "CantGeneralizeOverSorts";
      rejects ~bare:true ~options
        (path ^ "bad : x ＝ y\nbad {x = x} i = x\n")
        "at the endpoint i1");
  it "should distinguish absurd lambdas from clauses with absurd patterns"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source =
        {|
data E : Set where
data B : Set where
  yes : B
keep : (E → B) → E → B
keep f = f
|}
      in
      let check body = accepts ~bare:true ~options (source ^ body) in
      let reject body = rejects ~bare:true ~options (source ^ body) in
      check "f : E → B\nf = keep do λ ()\n";
      check "f : E → B\nf = keep (λ ( {- gap -} ))\n";
      check "f : B → E → B\nf = λ b ()\n";
      check "f : B → E → B\nf = λ where\n  yes → keep λ ()\n";
      reject "f : B → B → B\nf = λ where\n  yes → λ ()\n"
        "the constructor yes applies";
      reject "f : E → E → B\nf = λ where\n  () → λ ()\n"
        "AbsurdPatternRequiresAbsentRHS";
      reject "f : B → B\nf = λ ()\n" "the constructor yes applies";
      reject "f : E → E → B\nf () = λ ()\n" "AbsurdPatternRequiresAbsentRHS";
      reject "f : E → B\nf = λ ()\ng : E → B\ng () = yes\n"
        "AbsurdPatternRequiresAbsentRHS");
  it "should unfold abstract definitions only in abstract definitions"
    (fun () ->
      let block = "abstract\n  secret : ℕ\n  secret = 2\n" in
      accepts
        (block
       ^ "  known : secret ≡ 2\n\
         \  known = refl\n\
          used : secret ≡ 2\n\
          used = known\n");
      rejects
        (block ^ "leaks : secret ≡ 2\nleaks = refl\n")
        "secret ≡ secret !=< secret ≡ 2";
      (* The block of the definition seals it, wherever its signature is. *)
      rejects "private\n  q : ℕ\nabstract\n  q = 0\nt : q ≡ 0\nt = refl\n"
        "q ≡ q !=< q ≡ 0";
      (* A type signature does not unfold them, even in the block. *)
      rejects
        "abstract\n\
        \  Num : Set\n\
        \  Num = ℕ\n\
        \  same : (n : Num) → n + 0 ≡ n\n\
        \  same n = refl\n"
        "Num !=< Nat";
      (* Nor does a sibling module, or a parent through its child. *)
      rejects
        "module A where\n\
        \  abstract\n\
        \    one : ℕ\n\
        \    one = 1\n\
         module B where\n\
        \  abstract\n\
        \    seen : A.one ≡ 1\n\
        \    seen = refl\n"
        "!=<";
      accepts
        "abstract\n\
        \  one : ℕ\n\
        \  one = 1\n\
         module Child where\n\
        \  abstract\n\
        \    seen : one ≡ 1\n\
        \    seen = refl\n";
      (* A separate file named as a child module is no submodule. *)
      let sealed =
        ( "Sealed",
          "module Sealed where\n\
           open import Agda.Builtin.Nat\n\
           abstract\n\
          \  secret : Nat\n\
          \  secret = 1\n" )
      in
      let child =
        ( "Sealed.Child",
          "module Sealed.Child where\n\
           open import Agda.Builtin.Equality\n\
           open import Sealed\n\
           abstract\n\
          \  peek : secret ≡ 1\n\
          \  peek = refl\n" )
      in
      rejects ~modules:[ sealed; child ] "open import Sealed.Child\n" "!=<");
  it "should compare sealed applications only by their arguments" (fun () ->
      let block = "abstract\n  same : ℕ → ℕ\n  same n = n\n" in
      accepts (block ^ "equal : same 1 ≡ same 1\nequal = refl\n");
      rejects (block ^ "apart : same 1 ≡ same 2\napart = refl\n") "!=<";
      rejects (block ^ "value : same 1 ≡ 1\nvalue = refl\n") "!=<";
      (* A metavariable equal to a sealed application does not unfold it. *)
      rejects
        (block
       ^ "first : {n : ℕ} → n ≡ 1 → ℕ\n\
          first _ = 0\n\
          use : ℕ\n\
          use = first {same 1} refl\n")
        "!=<");
  it "should hide the constructors and eta-equality of abstract types"
    (fun () ->
      let block =
        "abstract\n  data D : Set where\n    c : D\n  record U : Set where\n"
      in
      rejects (block ^ "d : D\nd = c\n")
        "Constructor c is abstract, thus, not in scope here";
      rejects
        (block ^ "f : D → ℕ\nf c = 0\n")
        "cannot split on abstract data type D";
      rejects
        (block ^ "f : D → ℕ\nf ()\n")
        "cannot split on abstract data type D";
      rejects (block ^ "u : (a b : U) → a ≡ b\nu a b = refl\n") "!=<";
      accepts
        (block ^ "  d : D\n  d = c\n  u : (a b : U) → a ≡ b\n  u a b = refl\n");
      (* An abstract datatype is checked where abstract definitions unfold,
         a transparent one is not. *)
      let alias = "abstract\n  T : Set₁\n  T = Set\n  N : Set\n  N = ℕ\n" in
      accepts
        (alias
       ^ "  data E : T where\n\
         \    e : (n : N) → n ≡ 0 → E\n\
         \  record S : Set where\n\
         \    field\n\
         \      n : N\n\
         \      zero-n : n ≡ 0\n");
      rejects
        (alias ^ "data E : Set where\n  e : (n : N) → n ≡ 0 → E\n")
        "Nat !=< N");
  it "should seal where helpers and check termination through seals" (fun () ->
      rejects
        "abstract\n\
        \  value : ℕ\n\
        \  value = helper\n\
        \    module Helpers where\n\
        \    helper : ℕ\n\
        \    helper = 1\n\
         open Helpers using (helper)\n\
         one : helper ≡ 1\n\
         one = refl\n"
        "!=<";
      rejects "abstract\n  loop : ℕ → ℕ\n  loop n = loop n\n"
        "termination checking failed for loop";
      rejects "abstract\n  x : _\n  x = 0\n"
        "Missing type signature for abstract definition x.";
      rejects "opaque\n  x = 0\n"
        "Missing type signature for opaque definition x.");
  it "should stop an opaque block at a module declaration" (fun () ->
      let outer = "opaque\n  secret : ℕ\n  secret = 0\n" in
      let named = outer ^ "  module M where\n" in
      let value = named ^ "    f : ℕ\n    f = 0\n" in
      accepts (value ^ "p : M.f ≡ 0\np = refl\n");
      rejects (named ^ "    p : secret ≡ 0\n    p = refl\n") "!=<";
      rejects
        (named ^ "    opaque\n      f : ℕ\n      f = 0\np : M.f ≡ 0\np = refl\n")
        "!=<";
      rejects (value ^ "  g : ℕ\n  g = 0\np : g ≡ 0\np = refl\n") "!=<";
      let local body =
        {|
opaque
  owner : ℕ
  owner = f 0
    where
    module _ (n : ℕ) where
      f : _
      f = |}
        ^ body ^ "\n"
      in
      accepts (local "n");
      rejects (local "true") "!=<");
  it "should infer let annotations inside sealed definitions" (fun () ->
      let check block =
        let source rhs = block ^ "\n  f : ℕ\n  f = " ^ rhs ^ "\n" in
        accepts (source "let x : _; x = 0 in x");
        accepts (source "let p : _ ≡ 0; p = refl in 0");
        rejects (source "let p : _ ≡ 0; p = true in 0") "Bool !=<";
        rejects (source "let p : _ ≡ _; p = refl in 0") "unsolved metavariable";
        rejects
          (source "0 where p : _ ≡ 0; p = refl")
          ("Missing type signature for " ^ block ^ " definition p.")
      in
      check "abstract";
      check "opaque");
  it "should keep the enclosing index when checking a local opaque signature"
    (fun () ->
      let source ?(local = "make 1") ?(target = "use c f") ?(value = "c") proof
          =
        Printf.sprintf
          {|
postulate
  F : ℕ → Set
  make : {n : ℕ} → ℕ → F n
  T : (n : ℕ) → F n → Set
  witness : {n : ℕ} (x : F n) → T n x
  use : {n : ℕ} (x : F n) → T n x → F n

test : F 0
test = %s
  where
  c = %s
  opaque
    f : T _ %s
    f = %s
|}
          target local value proof
      in
      accepts (source "witness c");
      accepts (source ~local:"make {0} 1" "witness c");
      accepts (source ~target:"make {0} 1" "witness {1} c");
      rejects (source "witness {1} c") "!=<";
      rejects (source ~target:"make {0} 1" "witness c") "unsolved metavariable";
      rejects
        (source ~value:"(make 1)" "witness {0} c")
        "Missing type signature for opaque definition f.";
      rejects
        (source "witness c" ^ "    g : F _\n    g = make {0} 1\n")
        "Missing type signature for opaque definition g.");
  it "should share a local record parameter's sort with a sealed signature"
    (fun () ->
      let source ?(result = "A") ?(binders = "f") ?(proof = "refl") block =
        {|open import Agda.Builtin.Equality using (_≡_; refl)
record Maps (A B : Set) : Set where
  field
    to : A → B
    from : B → A
record Iso (A B : Set) : Set where
  field
    maps : Maps A B
    law : ∀ x → Maps.to maps (Maps.from maps x) ≡ x
test : {A B : Set} → Iso A |}
        ^ result
        ^ {|
test = record { maps = equiv ; law = check }
  where
  equiv = record { to = λ a → a ; from = λ b → b }
  |}
        ^ block ^ "\n    check : ∀ " ^ binders
        ^ " → Maps.to equiv (Maps.from equiv f) ≡ f\n    check f = " ^ proof
        ^ "\n"
      in
      accepts ~bare:true (source "opaque");
      accepts ~bare:true (source "abstract");
      rejects ~bare:true (source ~result:"B" "opaque") "!=<";
      rejects ~bare:true (source ~proof:"_" "opaque") "unsolved metavariable";
      rejects ~bare:true (source ~binders:"{X : Set} (f : X)" "opaque") "!=<";
      rejects ~bare:true
        (source ~binders:"{X} (f : X)" "opaque")
        "Missing type signature for opaque definition check.";
      rejects ~bare:true
        (source ~binders:"{z} f" "opaque")
        "Missing type signature for opaque definition check.");
  it "should share a dependent function level below a sealed binder" (fun () ->
      let source block binder proof =
        {|
open import Agda.Builtin.Equality using (_≡_)
record Maps (A B : Set) : Set where
  field
    to : A → B
    from : B → A
record Iso (A B : Set) : Set where
  field
    maps : Maps A B
    law : ∀ x → Maps.to maps (Maps.from maps x) ≡ x
postulate
  lift : {A : Set} {B : A → Set} (g : A → A) →
         ((x : A) → B (g x)) → Maps A ((x : A) → B x)
  witness : {A B : Set} (m : Maps A B) → ∀ x → Maps.to m (Maps.from m x) ≡ x
test : {A : Set} {B : A → Set} (g : A → A) →
       ((x : A) → B (g x)) → Iso A ((x : A) → B x)
test g t = record { maps = equiv ; law = check }
  where
  equiv = lift g t
  |}
        ^ block ^ "\n    check : ∀ " ^ binder
        ^ " → Maps.to equiv (Maps.from equiv f) ≡ f\n    check f = " ^ proof
        ^ "\n"
      in
      accepts ~bare:true (source "opaque" "f" "witness equiv f");
      accepts ~bare:true (source "abstract" "f" "witness equiv f");
      rejects ~bare:true
        (source "opaque" "{z} f" "witness equiv f")
        "Missing type signature for opaque definition check.";
      rejects ~bare:true (source "opaque" "f" "_") "unsolved metavariable");
  it "should read a generalized carrier's sort in a refined opaque clause"
    (fun () ->
      let source universe signature clause =
        Printf.sprintf
          {|
private variable
  @0 A : %s
opaque
  owner : ℕ → A → ℕ
  owner zero _ = zero
  owner (suc n) _ = n
    where
      @0 helper : %s
      helper %s
|}
          universe signature clause
      in
      let signature = "∀ {@0 x y} → _≡_ {A = A} x y → _≡_ {A = A} y x" in
      let options = "{-# OPTIONS --erasure #-}\n" in
      accepts ~options (source "Set" signature "refl = refl");
      accepts ~options (source "Set₁" signature "refl = refl");
      rejects ~options
        (source "Set" "∀ {@0 x} → ℕ" "= zero")
        "Missing type signature for opaque definition helper.");
  it "should keep earlier blocks sealed after an empty unfolding list"
    (fun () ->
      let block = "opaque\n  x : ℕ\n  x = 3\nopaque\n  unfolding\n" in
      accepts (block ^ "  p : x ≡ x\n  p = refl\n");
      rejects (block ^ "  p : x ≡ 3\n  p = refl\n") "!=<";
      rejects "unfolding\n" "Unfolding declarations can only appear");
  it "should unfold opaque definitions in the blocks that unfold them"
    (fun () ->
      let block = "opaque\n  x : ℕ\n  x = 3\n  y : ℕ\n  y = 4\n" in
      accepts (block ^ "  known : x ≡ 3\n  known = refl\n");
      rejects (block ^ "leaks : x ≡ 3\nleaks = refl\n") "!=<";
      rejects (block ^ "opaque\n  other : x ≡ 3\n  other = refl\n") "!=<";
      (* Unfolding one name of a block unfolds the whole block, and a block
         that unfolds it, transitively. *)
      accepts
        (block
       ^ "opaque\n\
         \  unfolding x\n\
         \  z : ℕ\n\
         \  z = y\n\
          opaque\n\
         \  unfolding z\n\
         \  seen : z ≡ 4\n\
         \  seen = refl\n");
      rejects
        (block
       ^ "opaque\n\
         \  unfolding x\n\
         \  sum : ℕ\n\
         \  sum = x\n\
         \  late : sum ≡ 3\n\
         \  late = refl\n\
          unseen : sum ≡ 3\n\
          unseen = refl\n")
        "!=<";
      rejects
        (block ^ "opaque\n  z : ℕ\n  z = 0\n  unfolding x\n")
        "Unfolding declarations can only appear as the first declaration");
  it "should unfold through a module application but not through an alias"
    (fun () ->
      (* A copy made by applying a module unfolds as its original. *)
      accepts
        "module M (n : ℕ) where\n\
        \  opaque\n\
        \    secret : ℕ\n\
        \    secret = n\n\
         module N = M 1\n\
         opaque\n\
        \  unfolding N.secret\n\
        \  known : N.secret ≡ 1\n\
        \  known = refl\n";
      (* Pinned Agda warns that a transparent name in an unfolding clause has
         no effect, so the opaque name it mentions stays sealed. *)
      rejects
        "opaque\n\
        \  secret : ℕ\n\
        \  secret = 1\n\
         alias : ℕ\n\
         alias = secret\n\
         opaque\n\
        \  unfolding alias\n\
        \  known : secret ≡ 1\n\
        \  known = refl\n"
        "!=<");
  (* Conformance with SealedDefinitions in core/eval.agda (record 0485):
     outside its scope a sealed definition is a constant, so the answers
     there do not depend on its body, and a transparent definition that
     mentions it keeps it sealed when it unfolds. *)
  it "should give the same answers outside a seal for every sealed body"
    (fun () ->
      List.iter
        (fun body ->
          let block =
            "abstract\n  d : ℕ\n  d = " ^ body
            ^ "\n\
              \  inside : d + 1 ≡ suc d\n\
              \  inside = refl\n\
               e : ℕ\n\
               e = suc d\n\
               kept : e ≡ suc d\n\
               kept = refl\n"
          in
          accepts block;
          rejects
            (block ^ "stuck : d + 1 ≡ suc d\nstuck = refl\n")
            "(d + 1) ≡ (d + 1) !=< (d + 1) ≡ suc d";
          rejects (block ^ "value : e ≡ suc " ^ body ^ "\nvalue = refl\n") "!=<")
        [ "0"; "5" ]);
  it "should keep imported sealed definitions sealed" (fun () ->
      let lib =
        ( "Sealed",
          "module Sealed where\n\
           open import Agda.Builtin.Nat\n\
           abstract\n\
          \  hidden : Nat\n\
          \  hidden = 1\n\
           opaque\n\
          \  closed : Nat\n\
          \  closed = 2\n" )
      in
      rejects ~modules:[ lib ]
        "open import Sealed\nleaks : hidden ≡ 1\nleaks = refl\n" "!=<";
      rejects ~modules:[ lib ]
        "open import Sealed\nabstract\n  leaks : hidden ≡ 1\n  leaks = refl\n"
        "!=<";
      rejects ~modules:[ lib ]
        "open import Sealed\nleaks : closed ≡ 2\nleaks = refl\n" "!=<";
      accepts ~modules:[ lib ]
        "open import Sealed\n\
         opaque\n\
        \  unfolding closed\n\
        \  seen : closed ≡ 2\n\
        \  seen = refl\n")
