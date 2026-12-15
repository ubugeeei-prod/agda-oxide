let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it
    "should check reflection parents and reserve TC operations for embedded \
     modules" (fun () ->
      (* Name, Meta, and Float are postulates of type Set anywhere. *)
      accepts
        "postulate N F M : Set\n\
         {-# BUILTIN QNAME N #-}\n\
         {-# BUILTIN FLOAT F #-}\n\
         {-# BUILTIN AGDAMETA M #-}\n";
      rejects "N : Set\nN = ℕ\n{-# BUILTIN QNAME N #-}\n"
        "QNAME needs a postulate of type Set";
      rejects "postulate N : Set₁\n{-# BUILTIN FLOAT N #-}\n"
        "FLOAT needs a postulate of type Set";
      let reflection = "open import Agda.Builtin.Reflection using (var)\n" in
      rejects "record T : Set where\n{-# BUILTIN AGDATERM T #-}\n"
        "AGDATERM needs a datatype with exactly 10 constructors";
      rejects "data T : Set where\n  t : T\n{-# BUILTIN AGDATERMVAR t #-}\n"
        "AGDATERMVAR needs a constructor of AGDATERM";
      rejects
        (reflection ^ "{-# BUILTIN AGDATERMVAR zero #-}\n")
        "AGDATERMVAR needs a constructor of AGDATERM";
      rejects
        (reflection ^ "{-# BUILTIN AGDATCMRETURN zero #-}\n")
        "AGDATCMRETURN needs a postulate";
      rejects "postulate r : Set\n{-# BUILTIN AGDATCMANYTHING r #-}\n"
        "unsupported: builtin AGDATCMANYTHING";
      rejects
        "postulate r : Set\n{-# BUILTIN QNAME r #-}\n{-# BUILTIN QNAME r #-}\n"
        "duplicate binding for builtin QNAME";
      rejects
        "data T : Set where\n  a b c d e f : T\n{-# BUILTIN AGDASORT T #-}\n"
        "AGDASORT has unexpected constructor arities";
      rejects
        (reflection ^ "{-# BUILTIN AGDATERMVAR var #-}\n")
        "duplicate binding for builtin AGDATERMVAR";
      rejects "postulate TC : Set → Set\n{-# BUILTIN AGDATCM TC #-}\n"
        "AGDATCM needs its type-checking monad signature";
      rejects "postulate r : Set\n{-# BUILTIN AGDATCMRETURN r #-}\n"
        "AGDATCMRETURN needs AGDATCM");
  it "should check both level parameters of external TC bindings" (fun () ->
      let source returned first last =
        Printf.sprintf
          {|
module test where
open import Agda.Primitive using (Level)
postulate TC : {ℓ : Level} → Set ℓ → Set ℓ
{-# BUILTIN AGDATCM TC #-}
postulate ret : {ℓ : Level} {A : Set ℓ} → A → %s
{-# BUILTIN AGDATCMRETURN ret #-}
postulate bind : {a b : Level} {A : Set a} {B : Set b} → TC %s → (A → TC B) → TC %s
{-# BUILTIN AGDATCMBIND bind #-}
|}
          returned first last
      in
      accepts ~bare:true (source "TC A" "A" "B");
      rejects ~bare:true (source "A" "A" "B") "AGDATCMRETURN needs";
      rejects ~bare:true (source "TC A" "B" "B") "AGDATCMBIND needs";
      rejects ~bare:true (source "TC A" "A" "A") "AGDATCMBIND needs");
  it "should check reflected sorts at their bound field types" (fun () ->
      let source first role =
        "data U : Set where\n  a : " ^ first
        ^ " → U\n\
          \  b c d e : ℕ → U\n\
          \  f : U\n\
           {-# BUILTIN AGDASORT U #-}\n\
           {-# BUILTIN " ^ role ^ " #-}\n"
      in
      accepts (source "ℕ" "AGDASORTLIT a");
      rejects (source "U" "AGDASORTLIT a") "AGDASORTLIT needs";
      rejects (source "ℕ" "AGDASORTLIT f") "AGDASORTLIT needs";
      rejects (source "ℕ" "AGDASORTSET a") "AGDASORTSET needs AGDATERM");
  it "should bind the checked annotation and payload of a reflected abstraction"
    (fun () ->
      let source annotation =
        {|
import Agda.Primitive as P
import Agda.Builtin.String as S
data Box {a : P.Level} (A : Set a) : Set a where
  box : |}
        ^ annotation
        ^ {| → A → Box A
{-# BUILTIN ABS Box #-}
{-# BUILTIN ABSABS box #-}
|}
      in
      accepts (source "S.String");
      rejects (source "A") "ABS needs a universe-polymorphic wrapper";
      rejects
        (source "S.String → S.String")
        "ABS needs a universe-polymorphic wrapper");
  it "should check reflection fields by role independently of declaration order"
    (fun () ->
      let source field unrelated =
        {|
postulate F : Set
{-# BUILTIN FLOAT F #-}
data P : Set where
  u : P
  r : |}
        ^ field
        ^ {| → P
{-# BUILTIN PRECEDENCE P #-}
{-# BUILTIN PRECUNRELATED |}
        ^ unrelated ^ {| #-}
{-# BUILTIN PRECRELATED r #-}
|}
      in
      accepts (source "F" "u");
      rejects (source "F" "r") "PRECUNRELATED needs";
      rejects (source "{x : F}" "u") "PRECRELATED needs";
      rejects (source "ℕ" "u") "PRECRELATED needs");
  it "should require closed nullary constructors for reflected visibility"
    (fun () ->
      let source result =
        "data V : Set where\n  a b c : " ^ result
        ^ "\n\
           {-# BUILTIN HIDING V #-}\n\
           {-# BUILTIN VISIBLE a #-}\n\
           {-# BUILTIN HIDDEN b #-}\n\
           {-# BUILTIN INSTANCE c #-}\n"
      in
      accepts (source "V");
      rejects (source "V → V") "HIDING has unexpected constructor arities";
      rejects
        "data V (X : Set) : Set where\n\
        \  a b c : V X\n\
         {-# BUILTIN HIDING V #-}\n"
        "HIDING needs a closed datatype");
  it "should check both recursion and metadata in reflected blockers" (fun () ->
      let source element =
        {|
postulate M : Set
{-# BUILTIN AGDAMETA M #-}
data B : Set where
  any : List |}
        ^ element
        ^ {| → B
  all : List B → B
  meta : M → B
{-# BUILTIN AGDABLOCKER B #-}
{-# BUILTIN AGDABLOCKERANY any #-}
{-# BUILTIN AGDABLOCKERALL all #-}
{-# BUILTIN AGDABLOCKERMETA meta #-}
|}
      in
      accepts (source "B");
      rejects (source "M") "AGDABLOCKERANY needs")
