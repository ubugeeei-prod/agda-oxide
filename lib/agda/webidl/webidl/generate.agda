{-# OPTIONS --safe --without-K #-}

-- Generate Agda bindings from a subset of WebIDL. The input declares
-- interfaces with an optional parent, attributes and operations; the output
-- is an `ag2o-ffi_js` module of opaque types and postulated accessors whose
-- `{-# COMPILE JS #-}` glue converts between the backend's representation
-- and JavaScript's. The generator itself is safe Agda: it is compiled by
-- the JavaScript backend and run under Node, and the examples below are
-- checked by evaluation.
--
-- Types: DOMString ↦ String, boolean ↦ Bool, double ↦ Float,
-- unsigned long ↦ Nat (read as the number itself, since every unsigned
-- long is below 2⁵³; passed through Number, which also reads a natural held
-- as a bigint), undefined ↦ ⊤, T? ↦ Maybe T
-- (null ↔ nothing), EventListener ↦ (Event → JS ⊤), any other name ↦ the
-- interface of that name. A parent gives an upcast `I-as-P`. An interface
-- named Window also gives `window : JS Window`, the global object.
module webidl.generate where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharEquality; primIsAlpha; primIsDigit; primIsSpace)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.String using
  (String; primStringToList; primStringFromList; primStringAppend; primStringEquality; primShowNat)

infixr 5 _++_
infixr 2 _||_
infix 0 if_then_else_

_++_ : String → String → String
_++_ = primStringAppend

_||_ : Bool → Bool → Bool
true || _ = true
false || b = b

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else _ = x
if false then _ else y = y

concat : List String → String
concat [] = ""
concat (s ∷ ss) = s ++ concat ss

reverse-onto : {A : Set} → List A → List A → List A
reverse-onto [] acc = acc
reverse-onto (x ∷ xs) acc = reverse-onto xs (x ∷ acc)

length : {A : Set} → List A → Nat
length [] = 0
length (_ ∷ xs) = suc (length xs)

------------------------------------------------------------------------
-- Tokens

data Token : Set where
  word : String → Token
  punct : Char → Token

word-char : Char → Bool
word-char c = primIsAlpha c || primIsDigit c || primCharEquality c '_'

flush : List Char → List Token → List Token
flush [] ts = ts
flush (c ∷ cs) ts = word (primStringFromList (reverse-onto (c ∷ cs) [])) ∷ ts

-- Each decision is a split on a Boolean, not a call of if_then_else_, so
-- only the chosen continuation is ever computed, by the checker's evaluator
-- and by strict compiled code alike.
mutual
  -- [acc] holds the current word's characters, newest first.
  lex-go : List Char → List Char → List Token
  lex-go acc [] = flush acc []
  lex-go acc (c ∷ cs) = lex-char (word-char c) acc c cs

  lex-char : Bool → List Char → Char → List Char → List Token
  lex-char true acc c cs = lex-go (c ∷ acc) cs
  lex-char false acc c cs =
    flush acc (after (primIsSpace c) (primCharEquality c '/') c cs)

  -- A comment runs from / to the end of the line.
  after : Bool → Bool → Char → List Char → List Token
  after true _ _ cs = lex-go [] cs
  after false true _ cs = skip-line cs
  after false false c cs = punct c ∷ lex-go [] cs

  skip-line : List Char → List Token
  skip-line [] = []
  skip-line (c ∷ cs) = skip-char (primCharEquality c '\n') cs

  skip-char : Bool → List Char → List Token
  skip-char true cs = lex-go [] cs
  skip-char false cs = skip-line cs

tokens : String → List Token
tokens s = lex-go [] (primStringToList s)

------------------------------------------------------------------------
-- Declarations

record Ty : Set where
  constructor ty
  field
    type-name : String
    nullable : Bool

data Arg : Set where
  arg : Ty → String → Arg

data Member : Set where
  attribute : Bool → Ty → String → Member
  operation : Ty → String → List Arg → Member

record Interface : Set where
  constructor interface
  field
    name : String
    parent : Maybe String
    members : List Member

data Result (A : Set) : Set where
  ok : A → List Token → Result A
  failed : Result A

is : String → String → Bool
is = primStringEquality

punct-is : Char → Char → Bool
punct-is = primCharEquality

nullable-suffix : String → List Token → Result Ty
nullable-suffix n (punct q ∷ rest) =
  if punct-is q '?' then ok (ty n true) rest else ok (ty n false) (punct q ∷ rest)
nullable-suffix n rest = ok (ty n false) rest

-- A type name, "unsigned long", and an optional "?".
parse-type : List Token → Result Ty
parse-type (word u ∷ word l ∷ rest) =
  if is u "unsigned" then nullable-suffix ("unsigned " ++ l) rest
  else nullable-suffix u (word l ∷ rest)
parse-type (word n ∷ rest) = nullable-suffix n rest
parse-type _ = failed

cons-arg : Arg → Result (List Arg) → Result (List Arg)
cons-arg a (ok as rest) = ok (a ∷ as) rest
cons-arg _ failed = failed

-- Arguments after "(", up to and including ")".
parse-args : Nat → List Token → Result (List Arg)
parse-args zero _ = failed
parse-args (suc fuel) (punct c ∷ rest) =
  if punct-is c ')' then ok [] rest else failed
parse-args (suc fuel) ts = after-type (parse-type ts)
  where
  after-type : Result Ty → Result (List Arg)
  after-type (ok t (word n ∷ punct c ∷ rest)) =
    if punct-is c ')' then ok (arg t n ∷ []) rest
    else if punct-is c ',' then cons-arg (arg t n) (parse-args fuel rest)
    else failed
  after-type _ = failed

attribute-rest : Bool → List Token → Result Member
attribute-rest ro ts = after-type (parse-type ts)
  where
  after-type : Result Ty → Result Member
  after-type (ok t (word n ∷ punct s ∷ rest)) =
    if punct-is s ';' then ok (attribute ro t n) rest else failed
  after-type _ = failed

operation-end : Ty → String → Result (List Arg) → Result Member
operation-end t n (ok as (punct s ∷ rest)) =
  if punct-is s ';' then ok (operation t n as) rest else failed
operation-end _ _ _ = failed

operation-rest : Nat → Ty → String → List Token → Result Member
operation-rest fuel t n (punct p ∷ rest) =
  if punct-is p '(' then operation-end t n (parse-args fuel rest) else failed
operation-rest _ _ _ _ = failed

-- "readonly attribute T n;", "attribute T n;" or "T n(args);".
parse-member : Nat → List Token → Result Member
parse-member fuel (word r ∷ rest) =
  if is r "readonly" then readonly rest
  else if is r "attribute" then attribute-rest false rest
  else plain (parse-type (word r ∷ rest))
  where
  readonly : List Token → Result Member
  readonly (word a ∷ rest′) =
    if is a "attribute" then attribute-rest true rest′ else failed
  readonly _ = failed
  plain : Result Ty → Result Member
  plain (ok t (word n ∷ rest′)) = operation-rest fuel t n rest′
  plain _ = failed
parse-member _ _ = failed

cons-member : Member → Result (List Member) → Result (List Member)
cons-member m (ok ms rest) = ok (m ∷ ms) rest
cons-member _ failed = failed

-- Members after "{", up to and including "};".
parse-members : Nat → List Token → Result (List Member)
parse-members zero _ = failed
parse-members (suc fuel) (punct b ∷ punct s ∷ rest) =
  if punct-is b '}' then (if punct-is s ';' then ok [] rest else failed)
  else failed
parse-members (suc fuel) ts = next (parse-member fuel ts)
  where
  next : Result Member → Result (List Member)
  next (ok m rest) = cons-member m (parse-members fuel rest)
  next failed = failed

parse-interfaces : Nat → List Token → Maybe (List Interface)
parse-interfaces _ [] = just []
parse-interfaces zero _ = nothing
parse-interfaces (suc fuel) (word i ∷ word n ∷ punct c ∷ rest) =
  if is i "interface" then
    (if punct-is c ':' then with-parent rest
     else if punct-is c '{' then body nothing (parse-members fuel rest)
     else nothing)
  else nothing
  where
  prepend : Interface → Maybe (List Interface) → Maybe (List Interface)
  prepend i (just rest′) = just (i ∷ rest′)
  prepend _ nothing = nothing
  body : Maybe String → Result (List Member) → Maybe (List Interface)
  body parent (ok ms rest′) = prepend (interface n parent ms) (parse-interfaces fuel rest′)
  body _ failed = nothing
  with-parent : List Token → Maybe (List Interface)
  with-parent (word p ∷ punct o ∷ rest′) =
    if punct-is o '{' then body (just p) (parse-members fuel rest′) else nothing
  with-parent _ = nothing
parse-interfaces _ _ = nothing

parse : String → Maybe (List Interface)
parse s = parse-interfaces (length ts) ts
  where
  ts = tokens s

------------------------------------------------------------------------
-- Agda types and JavaScript conversions

base-type : String → String
base-type n =
  if is n "DOMString" then "String"
  else if is n "boolean" then "Bool"
  else if is n "double" then "Float"
  else if is n "unsigned long" then "Nat"
  else if is n "undefined" then "⊤"
  else if is n "EventListener" then "(Event → JS ⊤)"
  else n

agda-type : Ty → String
agda-type (ty n true) = "(Maybe " ++ base-type n ++ ")"
agda-type (ty n false) = base-type n

-- A JavaScript value read from the host, as the backend represents it.
from-js : Ty → String → String
from-js (ty n nullable) v = wrap nullable (convert n)
  where
  convert : String → String → String
  convert n x =
    if is n "undefined" then "void (" ++ x ++ ")"
    else x
  wrap : Bool → (String → String) → String
  wrap true f = "((v) => v === null ? { tag: 1 } : { tag: 0, f0: " ++ f "v" ++ " })(" ++ v ++ ")"
  wrap false f = f v

-- An Agda value passed to the host.
to-js : Ty → String → String
to-js (ty n nullable) v = wrap nullable (convert n)
  where
  convert : String → String → String
  convert n x =
    if is n "unsigned long" then "Number(" ++ x ++ ")"
    else if is n "EventListener" then "((e) => " ++ x ++ "(e)())"
    else x
  wrap : Bool → (String → String) → String
  wrap true f = "(" ++ v ++ ".tag === 0 ? " ++ f (v ++ ".f0") ++ " : null)"
  wrap false f = f v

------------------------------------------------------------------------
-- WebAssembly kinds

-- How a value crosses into a `{-# COMPILE WASM #-}` host function: the
-- Wasm backend passes naturals as bigint, Booleans as 0 or 1, floats as
-- numbers, nullable values as null or the value, and listeners as
-- functions (decision 1366).
wasm-kind : Ty → String
wasm-kind (ty n true) = "maybe"
wasm-kind (ty n false) =
  if is n "unsigned long" then "nat"
  else if is n "boolean" then "bool"
  else if is n "double" then "float"
  else if is n "EventListener" then "callback"
  else if is n "undefined" then "unit"
  else "any"

-- A host value returned to Wasm.
wasm-from : Ty → String → String
wasm-from (ty n false) x =
  if is n "unsigned long" then "BigInt(" ++ x ++ ")"
  else if is n "undefined" then "void (" ++ x ++ ")"
  else x
wasm-from (ty n true) x = x

-- A Wasm value passed to the host.
wasm-to : Ty → String → String
wasm-to (ty n false) x =
  if is n "unsigned long" then "Number(" ++ x ++ ")"
  else if is n "boolean" then "(" ++ x ++ " !== 0)"
  else x
wasm-to (ty n true) x = x

------------------------------------------------------------------------
-- Output

arg-name : Nat → String
arg-name n = "a" ++ primShowNat n

arrows : List Arg → String
arrows [] = ""
arrows (arg t _ ∷ as) = agda-type t ++ " → " ++ arrows as

lambdas : Nat → List Arg → String
lambdas _ [] = ""
lambdas k (_ ∷ as) = arg-name k ++ " => " ++ lambdas (suc k) as

call-args : Nat → List Arg → String
call-args _ [] = ""
call-args k (arg t _ ∷ []) = to-js t (arg-name k)
call-args k (arg t _ ∷ a ∷ as) =
  to-js t (arg-name k) ++ ", " ++ call-args (suc k) (a ∷ as)

wasm-kinds : List Arg → String
wasm-kinds [] = ""
wasm-kinds (arg t _ ∷ as) = " " ++ wasm-kind t ++ wasm-kinds as

wasm-params : Nat → List Arg → String
wasm-params _ [] = ""
wasm-params k (_ ∷ as) = ", " ++ arg-name k ++ wasm-params (suc k) as

wasm-args : Nat → List Arg → String
wasm-args _ [] = ""
wasm-args k (arg t _ ∷ []) = wasm-to t (arg-name k)
wasm-args k (arg t _ ∷ a ∷ as) =
  wasm-to t (arg-name k) ++ ", " ++ wasm-args (suc k) (a ∷ as)

binding : String → String → String → String → String
binding name type glue wasm =
  "postulate " ++ name ++ " : " ++ type ++ "\n{-# COMPILE JS " ++ name ++ " = " ++ glue ++ " #-}\n"
  ++ "{-# COMPILE WASM " ++ name ++ " = " ++ wasm ++ " #-}\n"

member : String → Member → String
member i (attribute readonly t n) =
  binding (i ++ "-" ++ n) (i ++ " → JS " ++ agda-type t)
    ("self => () => " ++ from-js t ("self." ++ n))
    ("action any -> " ++ wasm-kind t ++ " | (self) => " ++ wasm-from t ("self." ++ n))
  ++ (if readonly then ""
      else binding ("set-" ++ i ++ "-" ++ n) (i ++ " → " ++ agda-type t ++ " → JS ⊤")
             ("self => v => () => { self." ++ n ++ " = " ++ to-js t "v" ++ "; }")
             ("action any " ++ wasm-kind t ++ " -> unit | (self, v) => { self." ++ n
              ++ " = " ++ wasm-to t "v" ++ "; }"))
member i (operation t n as) =
  binding (i ++ "-" ++ n) (i ++ " → " ++ arrows as ++ "JS " ++ agda-type t)
    ("self => " ++ lambdas 0 as ++ "() => "
     ++ from-js t ("self." ++ n ++ "(" ++ call-args 0 as ++ ")"))
    ("action any" ++ wasm-kinds as ++ " -> " ++ wasm-kind t ++ " | (self" ++ wasm-params 0 as
     ++ ") => " ++ wasm-from t ("self." ++ n ++ "(" ++ wasm-args 0 as ++ ")"))

members : String → List Member → String
members i [] = ""
members i (m ∷ ms) = member i m ++ members i ms

declare : Interface → String
declare (interface n _ _) = "postulate " ++ n ++ " : Set\n"

define : Interface → String
define (interface n parent ms) = "\n-- " ++ n ++ "\n" ++ upcast parent ++ members n ms
  where
  upcast : Maybe String → String
  upcast nothing = ""
  upcast (just p) = binding (n ++ "-as-" ++ p) (n ++ " → " ++ p) "x => x" "identity"

has-window : List Interface → Bool
has-window [] = false
has-window (interface n _ _ ∷ rest) = is n "Window" || has-window rest

map-concat : (Interface → String) → List Interface → String
map-concat f [] = ""
map-concat f (i ∷ rest) = f i ++ map-concat f rest

header : String → String
header module-name = concat
  ( "{-# OPTIONS --without-K #-}\n\n"
  ∷ "-- Generated by webidl.generate. Do not edit. Every binding is trusted.\n"
  ∷ "module " ∷ module-name ∷ " where\n\n"
  ∷ "open import Agda.Builtin.Bool using (Bool)\n"
  ∷ "open import Agda.Builtin.Float using (Float)\n"
  ∷ "open import Agda.Builtin.Maybe using (Maybe)\n"
  ∷ "open import Agda.Builtin.Nat using (Nat)\n"
  ∷ "open import Agda.Builtin.String using (String)\n"
  ∷ "open import Agda.Builtin.Unit using (⊤)\n"
  ∷ "open import ffi_js.effect using (JS)\n\n"
  ∷ [])

-- The module text, or a comment saying where the input stopped parsing.
emit : String → Maybe (List Interface) → String
emit _ nothing = "-- webidl.generate: the input is outside the supported subset\n"
emit module-name (just found) =
  header module-name ++ map-concat declare found
  ++ (if has-window found
      then binding "window" "JS Window" "() => globalThis" "action -> any | () => globalThis"
      else "")
  ++ map-concat define found

generate : String → String → String
generate module-name source = emit module-name (parse source)

------------------------------------------------------------------------
-- Examples, checked by evaluation

lexes : tokens "interface A : B { };" ≡
  word "interface" ∷ word "A" ∷ punct ':' ∷ word "B" ∷ punct '{' ∷ punct '}' ∷ punct ';' ∷ []
lexes = refl

parses : parse "interface Text : Node { attribute DOMString data; unsigned long count(boolean deep); };" ≡
  just (interface "Text" (just "Node")
    (attribute false (ty "DOMString" false) "data"
     ∷ operation (ty "unsigned long" false) "count" (arg (ty "boolean" false) "deep" ∷ [])
     ∷ []) ∷ [])
parses = refl

nullable-result : member "Document" (operation (ty "Element" true) "getElementById" (arg (ty "DOMString" false) "id" ∷ [])) ≡
  "postulate Document-getElementById : Document → String → JS (Maybe Element)\n{-# COMPILE JS Document-getElementById = self => a0 => () => ((v) => v === null ? { tag: 1 } : { tag: 0, f0: v })(self.getElementById(a0)) #-}\n{-# COMPILE WASM Document-getElementById = action any any -> maybe | (self, a0) => self.getElementById(a0) #-}\n"
nullable-result = refl

rejects : parse "interface { };" ≡ nothing
rejects = refl

undefined-result : member "Node" (operation (ty "undefined" false) "normalize" []) ≡
  "postulate Node-normalize : Node → JS ⊤\n{-# COMPILE JS Node-normalize = self => () => void (self.normalize()) #-}\n{-# COMPILE WASM Node-normalize = action any -> unit | (self) => void (self.normalize()) #-}\n"
undefined-result = refl
