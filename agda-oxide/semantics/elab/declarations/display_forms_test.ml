let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should display a qualified field as another instance projection"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source form =
        {|
record Notation (A : Set) : Set where
  field bottom : A
open Notation ⦃ ... ⦄
module _ (A : Set) where
  record Initial : Set where
    field bot : A
|}
        ^ "{-# DISPLAY " ^ form ^ " #-}\n"
      in
      accepts ~bare:true ~options (source "Initial.bot = bottom");
      List.iter
        (fun form ->
          rejects ~bare:true ~options (source form)
            "unsupported: --warning=error")
        [
          "Initial.bot = missing";
          "Initial.missing = bottom";
          "Initial.bot = bottom extra";
        ]);
  it "should resolve a named helper displayed as a binary operator" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let program rhs =
        {|
open import Agda.Builtin.Nat
_⊙_ : Nat → Nat → Nat
x ⊙ y = result
  module Aux where
    result : Nat
    result = x
{-# DISPLAY Aux.result a b = |}
        ^ rhs ^ " #-}\n"
      in
      accepts ~bare:true ~options (program "a ⊙ b");
      List.iter
        (fun rhs -> rejects ~bare:true ~options (program rhs) "UselessPragma")
        [ "a ⊙ a"; "a ⊗ b" ]);
  it "should check a helper displayed through its enclosing mixfix operator"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let program rhs =
        {|
open import Agda.Builtin.Nat
Pair[_,_] : Nat → Nat → Nat
Pair[ x , y ] = result module Pair[_,_] where
  result : Nat
  result = x
{-# DISPLAY Pair[_,_].result a b = |}
        ^ rhs ^ " #-}\n"
      in
      accepts ~bare:true ~options (program "Pair[ a , b ]");
      List.iter
        (fun rhs -> rejects ~bare:true ~options (program rhs) "UselessPragma")
        [ "Pair[ a , a ]"; "Pair[ a , c ]"; "Pair[ a , b" ]);
  it "should resolve displays through the imported record that owns a field"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let modules =
        [
          ( "Actions",
            {|module Actions where
record Choice (A : Set) : Set where
  field _<|>_ : A → A → A
        fail : A
|}
          );
        ]
      in
      let display opening arg =
        "open import Actions\nopen Choice " ^ opening ^ " public\n"
        ^ "{-# DISPLAY Choice._<|>_ _ m = _<|>_ " ^ arg ^ " #-}\n"
        ^ "{-# DISPLAY Choice.fail _ = fail #-}\n"
      in
      accepts ~options ~modules ~bare:true (display "⦃ ... ⦄" "m");
      rejects ~options ~modules ~bare:true
        (display "⦃ ... ⦄" "x")
        "UselessPragma";
      rejects ~options ~modules ~bare:true (display "" "m") "UselessPragma");
  it "should check a field display hiding indices before a mixfix helper"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source form =
        {|record R (A : Set) : Set where
  field
    get : A → A → A
    more : A → A → A → A
open R ⦃ ... ⦄
[_] : ∀ {A : Set} → A → A
[ x ] = x
|}
        ^ "{-# DISPLAY " ^ form ^ " #-}\n"
      in
      accepts ~bare:true ~options (source "R.get _ _ x = [ x ]");
      accepts ~bare:true ~options (source "R.more _ _ _ x = [ x ]");
      List.iter
        (fun form -> rejects ~bare:true ~options (source form) "UselessPragma")
        [
          "R.get _ _ x = [ y ]";
          "R.get _ _ x = ⟨ x ⟩";
          "R.get _ _ _ x = [ x ]";
          "R.more _ _ x = [ x ]";
        ]);
  it "should resolve the family and endpoint of transport display forms"
    (fun () ->
      let options =
        "{-# OPTIONS --erased-cubical -Werror -WnoUnsupportedIndexedMatch #-}\n"
      in
      let source form =
        {|
open import Agda.Primitive.Cubical using (I; i0; i1)
  renaming (primTransp to tr)
move : (A : I → Set) → A i0 → A i1
move A = tr A i0
module M where
  rev : (I → Set) → I → Set
  rev A i = A i
  seg : (I → Set) → I → I → Set
  seg A i j = A j
piece : (A : I → Set) → I → A i0 → A i1
piece A i = tr (M.rev (M.seg A i)) i0
|}
        ^ "{-# DISPLAY " ^ form ^ " #-}\n"
      in
      List.iter
        (fun form -> accepts ~bare:true ~options (source form))
        [
          "tr A i0 = move A";
          "tr A i0 = move A A";
          "tr (M.rev A) i0 = move A";
          "tr (M.seg A i) _ = piece A i";
          "tr (M.rev (M.seg A i)) _ = piece A i";
        ];
      List.iter
        (fun form -> rejects ~bare:true ~options (source form) "UselessPragma")
        [
          "tr (M.rev (M.miss A i)) _ = piece A i";
          "tr A i0 = absent A";
          "tr A i0 = move B";
          "tr (M.rev A) i0 = move B";
          "tr A i0 = tr A";
          "tr (M.rev A) i0 = tr A";
          "tr A i0 = move A i";
        ]);
  it "should follow helper targets re-exported by their enclosing module"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source selected forms =
        {|
f : Set → Set → Set
f A B = A
module f where
  sys : Set → Set
  sys A = A
module M where
  module Inner where
    sys : Set → Set
    sys A = A
    out : Set → Set
    out A = A
  open Inner public using (|}
        ^ selected ^ ")\n" ^ forms
      in
      let edge = "{-# DISPLAY f _ (M.sys x) = M.out x #-}\n" in
      let back = "{-# DISPLAY M.out (f.sys x) = f x #-}\n" in
      let both = source "sys; out" in
      accepts ~bare:true ~options (both edge);
      accepts ~bare:true ~options (both back);
      let reject body = rejects ~bare:true ~options body "UselessPragma" in
      reject (source "sys" edge);
      reject (source "out" edge);
      reject (both "{-# DISPLAY M.out (M.sys x) = M.out x #-}\n");
      reject (both (edge ^ back));
      reject (both (back ^ edge)));
  it "should track all nested display targets and reject return paths"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source forms =
        {|variable a : Set
f : Set → Set → Set
f A B = A
g : Set → Set → Set
g A B = B
module g where
  sys : Set → Set → Set
  sys A B = B
module h where
  sys : Set → Set
  sys A = A
  out : Set → Set
  out A = A
|}
        ^ String.concat ""
            (List.map (fun form -> "{-# DISPLAY " ^ form ^ " #-}\n") forms)
      in
      let first = "f _ (g.sys x) = g x" in
      let other = "f _ (h.sys x) = h.out x" in
      let back = "g _ x = f x" in
      accepts ~bare:true ~options (source [ first; other ]);
      accepts ~bare:true ~options
        (source [ "f {a} {_} (g.sys _ x) _ = g {a} x" ]);
      accepts ~bare:true ~options
        (source [ "f (g.sys x y) _ (h.sys x) = h.out x y" ]);
      List.iter
        (fun forms ->
          rejects ~bare:true ~options (source forms) "UselessPragma")
        [
          [ "f _ (g.sys x) = g y" ];
          [ "f _ (g.sys x y) = g x" ];
          [ "f _ (g.absent x) = g x" ];
          [ "f _ (g .sys x) = g x" ];
          [ "g _ (g.sys x) = g x" ];
          [ first; back ];
          [ back; first ];
          [ first; other; back ];
          [ other; "h.out _ (g.sys x) = g x"; back ];
        ]);
  it "should distinguish forwarded record methods from recursive displays"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let display application rhs =
        "record R (A : Set) : Set where\n\
        \  field _⊗_ : A → A → A\n\
        \  _⊙_ : A → A → A\n\
        \  x ⊙ y = y ⊗ x\n\
         open R " ^ application ^ " using (_⊙_)\n{-# DISPLAY R._⊙_ _ x y = "
        ^ rhs ^ " #-}\n"
      in
      let instance = display "⦃ ... ⦄" in
      accepts ~bare:true ~options (instance "x ⊙ y");
      List.iter
        (fun source ->
          rejects ~bare:true ~options source "unsupported: --warning=error")
        [
          display "" "x ⊙ y";
          instance "x ⊙ z";
          instance "x ⊙ x";
          instance "R._⊙_ x y";
        ]);
  it "should check projection display forms against the instance-opened copy"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let record =
        "record R (A : Set) : Set where\n\
        \  field\n\
        \    x : A\n\
        \    p : A → A\n\
        \    ⟦_⟧ : A → A\n\
        \    _⊗_ : A → A → A\n"
      in
      let display source form =
        record ^ source ^ " using (x; p; ⟦_⟧; _⊗_)\n{-# DISPLAY " ^ form
        ^ " #-}\n"
      in
      let instance = display "open R ⦃ ... ⦄" in
      List.iter
        (fun form -> accepts ~bare:true ~options (instance form))
        [
          "R.x _ = x";
          "R.p _ a = p a";
          "R.⟦_⟧ _ a = ⟦ a ⟧";
          "R._⊗_ _ a b = a ⊗ b";
        ];
      let refuse source =
        rejects ~bare:true ~options source "unsupported: --warning=error"
      in
      refuse (display "open R" "R.⟦_⟧ _ a = ⟦ a ⟧");
      refuse (instance "R.p _ a = p unknown");
      refuse (instance "R.p r a = p a");
      refuse (instance "R.p _ a = R.p a");
      refuse (instance "R._⊗_ _ a b = a ⊗ a"));
  it "should resolve qualified operators printed through opened projections"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source form =
        {|
import Agda.Builtin.Nat as N
record R (A : Set) : Set where
  field _+_ : A → A → A
open R ⦃ ... ⦄ using (_+_)
|}
        ^ "{-# DISPLAY " ^ form ^ " #-}\n"
      in
      accepts ~bare:true ~options (source "N._+_ = _+_");
      List.iter
        (fun form ->
          rejects ~bare:true ~options (source form)
            "unsupported: --warning=error")
        [ "N._+_ = N._+_"; "N._+_ = _⊛_"; "M._+_ = _+_"; "N._⊛_ = _⊛_" ]);
  it "should display an alias of a postulate under fatal warnings" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source = "postulate T : Set → Set\nS : Set → Set\nS = T\n" in
      let display = "{-# DISPLAY S = T #-}\n" in
      accepts ~bare:true ~options (source ^ display);
      accepts ~bare:true ~options
        ("postulate T : {X : Set} → X → X\nS : {X : Set} → X → X\nS = T\n"
       ^ display);
      List.iter
        (fun form ->
          rejects ~bare:true ~options
            (source ^ display ^ "{-# DISPLAY " ^ form ^ " #-}\n")
            "UselessPragma")
        [ "T = S"; "S = S"; "S = Q" ]);
  it "should check nested display patterns and reject indirect cycles"
    (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source =
        {|
postulate T : Set → Set → Set → Set
S : Set → Set → Set → Set
S = T
{-# DISPLAY S = T #-}
module M where
  f : Set → Set → Set → Set
  f A B C = C
data U : Set where
V : Set → Set → Set → Set → Set
V A B C D = T (M.f U B D) A C
|}
      in
      let display form = source ^ "{-# DISPLAY " ^ form ^ " #-}\n" in
      let valid = display "T (M.f U B D) A C = V A B C D" in
      accepts ~bare:true ~options valid;
      let reject code = rejects ~bare:true ~options code "UselessPragma" in
      reject (valid ^ "{-# DISPLAY V _ B = S B #-}\n");
      List.iter
        (fun form -> reject (display form))
        [
          "T (M.g U B D) A C = V A B C D";
          "T (M . f U B D) A C = V A B C D";
          "T (M.f U B D) A C = V A B C C";
          "T (M.f U B D) A C = T A B C D";
          "T (M.f U B D) A C = Q A B C D";
        ]);
  it "should check acyclic application displays and named eta constructors"
    (fun () ->
      let options = "{-# OPTIONS --exact-split -Werror #-}\n" in
      let definitions =
        {|open import Agda.Builtin.Sigma using (Σ; _,_)
{-# INLINE _,_ #-}
pair : {A B : Set} → A → B → Σ A (λ _ → B)
pair a b = a , b
S : {A : Set} → (A → Set) → Set
S {A} B = Σ A B
T : (A : Set) → (A → Set) → Set
T A B = Σ A B
|}
      in
      let source form = definitions ^ "{-# DISPLAY " ^ form ^ " #-}\n" in
      accepts ~bare:true ~options (source "Σ _ B = S B");
      accepts ~bare:true ~options (source "T _ B = S B");
      List.iter
        (fun form ->
          rejects ~bare:true ~options (source form)
            "unsupported: --warning=error")
        [
          "T _ B = T B";
          "T _ B = S C";
          "T _ B = Q B";
          "T _ B = S S";
          "Σ _ B = Σ B";
        ]);
  it "should resolve a unary prefix display to the aliased function" (fun () ->
      let options = "{-# OPTIONS -Werror #-}\n" in
      let source form =
        "data E : Set where\n¬_ : Set → Set\n¬ A = A → E\nNot = ¬_\n"
        ^ "{-# DISPLAY " ^ form ^ " #-}\n"
      in
      accepts ~bare:true ~options (source "Not A = ¬ A");
      List.iter
        (fun form ->
          rejects ~bare:true ~options (source form)
            "unsupported: --warning=error")
        [ "Not A = ¬ B"; "Not A = ¬ E"; "Not A = Not A"; "Not A = missing A" ])
