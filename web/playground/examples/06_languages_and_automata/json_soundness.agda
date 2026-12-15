module json_soundness where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Can an accepted text have two different spellings once printed?
-- This is the lossless parser and printer from json_parser. We prove
-- that each parser consumes exactly the prefix that its printer adds
-- back. In particular, if parse s ≡ just v then print v ≡ s.
--
-- Keeping every digit and the spelling of every escape is essential.
-- This compact grammar excludes whitespace between tokens, fractions,
-- exponents and Unicode escapes.

infixr 4 _,_
infixr 2 _×_

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

Input : Set
Input = List Char

------------------------------------------------------------------------
-- Characters and the values

-- Characters are compared through their code points, so a successful
-- test can be turned into an equality.
_≟_ : Char → Char → Bool
c ≟ d = primCharToNat c == primCharToNat d

data ⊥ : Set where

T : Bool → Set
T true  = ⊤
T false = ⊥

_&&_ : Bool → Bool → Bool
true  && b = b
false && b = false

not : Bool → Bool
not true  = false
not false = true

-- A character may be written as itself unless it is a dquote, a backslash
-- or a control character.
isPlain : Char → Bool
isPlain c = not (c ≟ '"') && (not (c ≟ '\\') && (31 < primCharToNat c))

data SChar : Set where
  plain : (c : Char) → T (isPlain c) → SChar
  dquote backslash slash backspace formfeed newline return tab : SChar

data Digit : Set where
  d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Digit

data JSON : Set
record Member : Set

data JSON where
  null   : JSON
  bool   : Bool → JSON
  -- `number neg d ds` is the integer written with an optional minus
  -- sign, then the digits `d ∷ ds`.
  number : Bool → Digit → List Digit → JSON
  string : List SChar → JSON
  array  : List JSON → JSON
  object : List Member → JSON

record Member where
  inductive
  constructor _↦_
  field
    key : List SChar
    val : JSON

------------------------------------------------------------------------
-- The printer. Each function writes in front of a continuation.

digitChar : Digit → Char
digitChar d0 = '0'
digitChar d1 = '1'
digitChar d2 = '2'
digitChar d3 = '3'
digitChar d4 = '4'
digitChar d5 = '5'
digitChar d6 = '6'
digitChar d7 = '7'
digitChar d8 = '8'
digitChar d9 = '9'

printDigits : List Digit → Input → Input
printDigits []       r = r
printDigits (d ∷ ds) r = digitChar d ∷ printDigits ds r

printSign : Bool → Input → Input
printSign true  r = '-' ∷ r
printSign false r = r

printChar : SChar → Input → Input
printChar (plain c _) r = c ∷ r
printChar dquote       r = '\\' ∷ '"' ∷ r
printChar backslash   r = '\\' ∷ '\\' ∷ r
printChar slash       r = '\\' ∷ '/' ∷ r
printChar backspace   r = '\\' ∷ 'b' ∷ r
printChar formfeed    r = '\\' ∷ 'f' ∷ r
printChar newline     r = '\\' ∷ 'n' ∷ r
printChar return      r = '\\' ∷ 'r' ∷ r
printChar tab         r = '\\' ∷ 't' ∷ r

printStr : List SChar → Input → Input
printStr []       r = r
printStr (x ∷ xs) r = printChar x (printStr xs r)

printV       : JSON → Input → Input
printElems   : List JSON → Input → Input
printMember  : Member → Input → Input
printMembers : List Member → Input → Input

printV null               r = 'n' ∷ 'u' ∷ 'l' ∷ 'l' ∷ r
printV (bool true)        r = 't' ∷ 'r' ∷ 'u' ∷ 'e' ∷ r
printV (bool false)       r = 'f' ∷ 'a' ∷ 'l' ∷ 's' ∷ 'e' ∷ r
printV (number s d ds)    r = printSign s (digitChar d ∷ printDigits ds r)
printV (string xs)        r = '"' ∷ printStr xs ('"' ∷ r)
printV (array [])         r = '[' ∷ ']' ∷ r
printV (array (v ∷ vs))   r = '[' ∷ printV v (printElems vs (']' ∷ r))
printV (object [])        r = '{' ∷ '}' ∷ r
printV (object (m ∷ ms))  r = '{' ∷ printMember m (printMembers ms ('}' ∷ r))

printElems []       r = r
printElems (v ∷ vs) r = ',' ∷ printV v (printElems vs r)

printMember (k ↦ v) r = '"' ∷ printStr k ('"' ∷ ':' ∷ printV v r)

printMembers []       r = r
printMembers (m ∷ ms) r = ',' ∷ printMember m (printMembers ms r)

print : JSON → Input
print v = printV v []

------------------------------------------------------------------------
-- The parser

-- The digit table is searched in order.
allDigits : List Digit
allDigits = d0 ∷ d1 ∷ d2 ∷ d3 ∷ d4 ∷ d5 ∷ d6 ∷ d7 ∷ d8 ∷ d9 ∷ []

findDigit : Char → List Digit → Maybe Digit
findDigit c []       = nothing
findDigit c (d ∷ ds) with c ≟ digitChar d
... | true  = just d
... | false = findDigit c ds

digitOf : Char → Maybe Digit
digitOf c = findDigit c allDigits

-- The longest run of digits. It recurses on the input and never fails.
munch : Input → List Digit × Input
munch []      = [] , []
munch (c ∷ s) with digitOf c
... | nothing = [] , c ∷ s
... | just d  with munch s
...   | ds , u = d ∷ ds , u

-- Expect a fixed word.
word : Input → Input → Maybe Input
word []       s       = just s
word (c ∷ cs) []      = nothing
word (c ∷ cs) (d ∷ s) with c ≟ d
... | true  = word cs s
... | false = nothing

-- Strings. A character is plain, the closing dquote, or an escape.
consR : ∀ {A : Set} → A → Maybe (List A × Input) → Maybe (List A × Input)
consR x nothing          = nothing
consR x (just (xs , s))  = just (x ∷ xs , s)

fromEq : ∀ {b} → b ≡ true → T b
fromEq refl = tt

parseStr : Input → Maybe (List SChar × Input)
classify : (c : Char) (b : Bool) → isPlain c ≡ b → Input → Maybe (List SChar × Input)
escape   : Input → Maybe (List SChar × Input)
special  : Char → Input → Maybe (List SChar × Input)

parseStr []      = nothing
parseStr (c ∷ s) = classify c (isPlain c) refl s

classify c true  e s = consR (plain c (fromEq e)) (parseStr s)
classify c false e s = special c s

special c s with c ≟ '"'
... | true  = just ([] , s)
... | false with c ≟ '\\'
...   | true  = escape s
...   | false = nothing

escapes : List (Char × SChar)
escapes = ('"' , dquote) ∷ ('\\' , backslash) ∷ ('/' , slash) ∷ ('b' , backspace)
        ∷ ('f' , formfeed) ∷ ('n' , newline) ∷ ('r' , return) ∷ ('t' , tab) ∷ []

findEscape : Char → List (Char × SChar) → Maybe SChar
findEscape c []             = nothing
findEscape c ((e , x) ∷ es) with c ≟ e
... | true  = just x
... | false = findEscape c es

escape []      = nothing
escape (c ∷ s) with findEscape c escapes
... | just x  = consR x (parseStr s)
... | nothing = nothing

-- Values. Every nested value costs one unit of fuel.
parseV       : Nat → Input → Maybe (JSON × Input)
dispatch     : Nat → Char → Input → Maybe (JSON × Input)
negative     : Input → Maybe (JSON × Input)
arrayOpen    : Nat → Input → Maybe (JSON × Input)
arrayFirst   : Nat → Input → Maybe (JSON × Input) → Maybe (JSON × Input)
parseElems   : Nat → Input → Maybe (List JSON × Input)
elemsCons    : Nat → Maybe (JSON × Input) → Maybe (List JSON × Input)
objectOpen   : Nat → Input → Maybe (JSON × Input)
objectFirst  : Nat → Input → Maybe (Member × Input) → Maybe (JSON × Input)
parseMember  : Nat → Input → Maybe (Member × Input)
memberKey    : Nat → Maybe (List SChar × Input) → Maybe (Member × Input)
memberVal    : List SChar → Maybe (JSON × Input) → Maybe (Member × Input)
parseMembers : Nat → Input → Maybe (List Member × Input)
membersCons  : Nat → Maybe (Member × Input) → Maybe (List Member × Input)

numberR : Bool → Digit → List Digit × Input → Maybe (JSON × Input)
numberR s d (ds , u) = just (number s d ds , u)

stringR : Maybe (List SChar × Input) → Maybe (JSON × Input)
stringR nothing          = nothing
stringR (just (xs , u))  = just (string xs , u)

after : JSON → Maybe Input → Maybe (JSON × Input)
after v nothing  = nothing
after v (just u) = just (v , u)

-- Close a compound value with its bracket.
closeR : ∀ {A : Set} → Char → (A → JSON) → Maybe (A × Input) → Maybe (JSON × Input)
closeR c f nothing             = nothing
closeR c f (just (x , []))     = nothing
closeR c f (just (x , d ∷ u)) with c ≟ d
... | true  = just (f x , u)
... | false = nothing

-- An empty compound value is tried only when no first element parses.
emptyOr : Char → JSON → Input → Maybe (JSON × Input)
emptyOr c v []      = nothing
emptyOr c v (d ∷ u) with c ≟ d
... | true  = just (v , u)
... | false = nothing

parseV zero    s       = nothing
parseV (suc n) []      = nothing
parseV (suc n) (c ∷ s) = dispatch n c s

dispatch n c s with digitOf c
... | just d  = numberR false d (munch s)
... | nothing with c ≟ 'n'
...   | true  = after null (word ('u' ∷ 'l' ∷ 'l' ∷ []) s)
...   | false with c ≟ 't'
...     | true  = after (bool true) (word ('r' ∷ 'u' ∷ 'e' ∷ []) s)
...     | false with c ≟ 'f'
...       | true  = after (bool false) (word ('a' ∷ 'l' ∷ 's' ∷ 'e' ∷ []) s)
...       | false with c ≟ '-'
...         | true  = negative s
...         | false with c ≟ '"'
...           | true  = stringR (parseStr s)
...           | false with c ≟ '['
...             | true  = arrayOpen n s
...             | false with c ≟ '{'
...               | true  = objectOpen n s
...               | false = nothing

negative []      = nothing
negative (c ∷ s) with digitOf c
... | just d  = numberR true d (munch s)
... | nothing = nothing

arrayOpen n s = arrayFirst n s (parseV n s)

arrayFirst n s nothing        = emptyOr ']' (array []) s
arrayFirst n s (just (v , u)) = closeR ']' (λ vs → array (v ∷ vs)) (parseElems n u)

parseElems zero    s       = just ([] , s)
parseElems (suc n) []      = just ([] , [])
parseElems (suc n) (c ∷ s) with c ≟ ','
... | true  = elemsCons n (parseV n s)
... | false = just ([] , c ∷ s)

elemsCons n nothing        = nothing
elemsCons n (just (v , u)) = consR v (parseElems n u)

objectOpen n s = objectFirst n s (parseMember n s)

objectFirst n s nothing        = emptyOr '}' (object []) s
objectFirst n s (just (m , u)) = closeR '}' (λ ms → object (m ∷ ms)) (parseMembers n u)

parseMember n []      = nothing
parseMember n (c ∷ s) with c ≟ '"'
... | true  = memberKey n (parseStr s)
... | false = nothing

memberKey n nothing               = nothing
memberKey n (just (k , []))       = nothing
memberKey n (just (k , c ∷ u)) with c ≟ ':'
... | true  = memberVal k (parseV n u)
... | false = nothing

memberVal k nothing        = nothing
memberVal k (just (v , u)) = just (k ↦ v , u)

parseMembers zero    s       = just ([] , s)
parseMembers (suc n) []      = just ([] , [])
parseMembers (suc n) (c ∷ s) with c ≟ ','
... | true  = membersCons n (parseMember n s)
... | false = just ([] , c ∷ s)

membersCons n nothing        = nothing
membersCons n (just (m , u)) = consR m (parseMembers n u)

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

parse : Input → Maybe JSON
parse s with parseV (length s) s
... | just (v , []) = just v
... | _             = nothing

------------------------------------------------------------------------
-- Lemmas about characters and order

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

==-sound : ∀ m n → (m == n) ≡ true → m ≡ n
==-sound zero    zero    e = refl
==-sound (suc m) (suc n) e = cong suc (==-sound m n e)
==-sound zero    (suc n) ()
==-sound (suc m) zero    ()

≟-sound : ∀ c d → (c ≟ d) ≡ true → c ≡ d
≟-sound c d e = primCharToNatInjective c d (==-sound (primCharToNat c) (primCharToNat d) e)

T-unique : ∀ b (x y : T b) → x ≡ y
T-unique true  x y = refl
T-unique false () y

-- After a value, the parser must not see a digit.
data Stop : Input → Set where
  end      : Stop []
  nondigit : ∀ {c s} → digitOf c ≡ nothing → Stop (c ∷ s)

------------------------------------------------------------------------
-- Soundness: the parser accepts only what the printer writes.

findDigit-sound : ∀ c ds {d} → findDigit c ds ≡ just d → digitChar d ≡ c
findDigit-sound c []       ()
findDigit-sound c (e ∷ ds) eq with c ≟ digitChar e in t
findDigit-sound c (e ∷ ds) refl | true  = sym (≟-sound c (digitChar e) t)
findDigit-sound c (e ∷ ds) eq   | false = findDigit-sound c ds eq

munch-sound : ∀ s {ds u} → munch s ≡ (ds , u) → printDigits ds u ≡ s × Stop u
munch-sound []      refl = refl , end
munch-sound (c ∷ s) eq with digitOf c in t
munch-sound (c ∷ s) refl | nothing = refl , nondigit t
munch-sound (c ∷ s) eq | just d with munch s in m
munch-sound (c ∷ s) refl | just d | ds , u with munch-sound s m
... | p , st rewrite findDigit-sound c allDigits t | p = refl , st

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

cong₂ : ∀ {A B C : Set} (f : A → B → C) {x x′ y y′} → x ≡ x′ → y ≡ y′ → f x y ≡ f x′ y′
cong₂ f refl refl = refl

_++_ : Input → Input → Input
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

word-sound : ∀ w s {u} → word w s ≡ just u → w ++ u ≡ s
word-sound []       s       refl = refl
word-sound (c ∷ cs) []      ()
word-sound (c ∷ cs) (d ∷ s) eq with c ≟ d in t
word-sound (c ∷ cs) (d ∷ s) eq | true  = cong₂ _∷_ (≟-sound c d t) (word-sound cs s eq)
word-sound (c ∷ cs) (d ∷ s) () | false

-- Every entry of the escape table is printed as a backslash and its key.
Good : List (Char × SChar) → Set
Good []             = ⊤
Good ((e , x) ∷ es) = (∀ r → printChar x r ≡ '\\' ∷ e ∷ r) × Good es

good-escapes : Good escapes
good-escapes = (λ r → refl) , (λ r → refl) , (λ r → refl) , (λ r → refl)
             , (λ r → refl) , (λ r → refl) , (λ r → refl) , (λ r → refl) , tt

findEscape-sound : ∀ c es {x} → Good es → findEscape c es ≡ just x → ∀ r → printChar x r ≡ '\\' ∷ c ∷ r
findEscape-sound c []             g          ()
findEscape-sound c ((e , y) ∷ es) (p , g) eq with c ≟ e in t
findEscape-sound c ((e , y) ∷ es) (p , g) refl | true  =
  λ r → trans (p r) (cong (λ k → '\\' ∷ k ∷ r) (sym (≟-sound c e t)))
findEscape-sound c ((e , y) ∷ es) (p , g) eq   | false = findEscape-sound c es g eq

str-sound      : ∀ s {xs u} → parseStr s ≡ just (xs , u) → printStr xs ('"' ∷ u) ≡ s
classify-sound : ∀ c b (e : isPlain c ≡ b) s {xs u} →
  classify c b e s ≡ just (xs , u) → printStr xs ('"' ∷ u) ≡ c ∷ s
special-sound  : ∀ c s {xs u} → special c s ≡ just (xs , u) → printStr xs ('"' ∷ u) ≡ c ∷ s
escape-sound   : ∀ s {xs u} → escape s ≡ just (xs , u) → printStr xs ('"' ∷ u) ≡ '\\' ∷ s

str-sound []      ()
str-sound (c ∷ s) eq = classify-sound c (isPlain c) refl s eq

classify-sound c true e s eq with parseStr s in p
classify-sound c true e s refl | just (ys , u) = cong (c ∷_) (str-sound s p)
classify-sound c true e s ()   | nothing
classify-sound c false e s eq = special-sound c s eq

special-sound c s eq with c ≟ '"' in t
special-sound c s refl | true = cong (_∷ s) (sym (≟-sound c '"' t))
special-sound c s eq   | false with c ≟ '\\' in t′
special-sound c s eq   | false | true  =
  trans (escape-sound s eq) (cong (_∷ s) (sym (≟-sound c '\\' t′)))
special-sound c s ()   | false | false

escape-sound []      ()
escape-sound (c ∷ s) eq with findEscape c escapes in t
escape-sound (c ∷ s) eq | just x with parseStr s in p
escape-sound (c ∷ s) refl | just x | just (ys , u) =
  trans (findEscape-sound c escapes good-escapes t (printStr ys ('"' ∷ u)))
        (cong (λ k → '\\' ∷ c ∷ k) (str-sound s p))
escape-sound (c ∷ s) () | just x | nothing
escape-sound (c ∷ s) () | nothing

emptyOr-sound : ∀ c v s {w u} → emptyOr c v s ≡ just (w , u) → (w ≡ v) × (c ∷ u ≡ s)
emptyOr-sound c v []      ()
emptyOr-sound c v (d ∷ s) eq with c ≟ d in t
emptyOr-sound c v (d ∷ s) refl | true  = refl , cong (_∷ s) (≟-sound c d t)
emptyOr-sound c v (d ∷ s) ()   | false

value-sound    : ∀ n s {v u} → parseV n s ≡ just (v , u) → printV v u ≡ s
dispatch-sound : ∀ n c s {v u} → dispatch n c s ≡ just (v , u) → printV v u ≡ c ∷ s
negative-sound : ∀ s {v u} → negative s ≡ just (v , u) → printV v u ≡ '-' ∷ s
array-sound    : ∀ n s {v u} → arrayOpen n s ≡ just (v , u) → printV v u ≡ '[' ∷ s
elems-sound    : ∀ n s {vs u} → parseElems n s ≡ just (vs , u) → printElems vs u ≡ s
object-sound   : ∀ n s {v u} → objectOpen n s ≡ just (v , u) → printV v u ≡ '{' ∷ s
member-sound   : ∀ n s {m u} → parseMember n s ≡ just (m , u) → printMember m u ≡ s
members-sound  : ∀ n s {ms u} → parseMembers n s ≡ just (ms , u) → printMembers ms u ≡ s

value-sound zero    s       ()
value-sound (suc n) []      ()
value-sound (suc n) (c ∷ s) eq = dispatch-sound n c s eq

number-sound : ∀ c s d neg {v u} → digitOf c ≡ just d → numberR neg d (munch s) ≡ just (v , u) →
  printV v u ≡ printSign neg (c ∷ s)
number-sound c s d neg t eq with munch s in m
number-sound c s d false t refl | ds , u =
  cong₂ _∷_ (findDigit-sound c allDigits t) (_×_.fst (munch-sound s m))
number-sound c s d true t refl | ds , u =
  cong ('-' ∷_) (cong₂ _∷_ (findDigit-sound c allDigits t) (_×_.fst (munch-sound s m)))

word-value : ∀ c k x w s {v u} → (c ≟ k) ≡ true → after x (word w s) ≡ just (v , u) →
  printV v u ≡ k ∷ (w ++ u) → printV v u ≡ c ∷ s
word-value c k x w s t eq pr with word w s in p
word-value c k x w s t refl pr | just u = trans pr (cong₂ _∷_ (sym (≟-sound c k t)) (word-sound w s p))
word-value c k x w s t () pr   | nothing

dispatch-sound n c s eq with digitOf c in t
dispatch-sound n c s eq | just d = number-sound c s d false t eq
dispatch-sound n c s eq | nothing with c ≟ 'n' in t1
dispatch-sound n c s eq | nothing | true = word-value c 'n' null _ s t1 eq (lemma eq)
  where
  lemma : ∀ {v u} → after null (word ('u' ∷ 'l' ∷ 'l' ∷ []) s) ≡ just (v , u) →
    printV v u ≡ 'n' ∷ ('u' ∷ 'l' ∷ 'l' ∷ []) ++ u
  lemma eq with word ('u' ∷ 'l' ∷ 'l' ∷ []) s
  lemma refl | just u = refl
  lemma ()   | nothing
dispatch-sound n c s eq | nothing | false with c ≟ 't' in t2
dispatch-sound n c s eq | nothing | false | true = word-value c 't' (bool true) _ s t2 eq (lemma eq)
  where
  lemma : ∀ {v u} → after (bool true) (word ('r' ∷ 'u' ∷ 'e' ∷ []) s) ≡ just (v , u) →
    printV v u ≡ 't' ∷ ('r' ∷ 'u' ∷ 'e' ∷ []) ++ u
  lemma eq with word ('r' ∷ 'u' ∷ 'e' ∷ []) s
  lemma refl | just u = refl
  lemma ()   | nothing
dispatch-sound n c s eq | nothing | false | false with c ≟ 'f' in t3
dispatch-sound n c s eq | nothing | false | false | true = word-value c 'f' (bool false) _ s t3 eq (lemma eq)
  where
  lemma : ∀ {v u} → after (bool false) (word ('a' ∷ 'l' ∷ 's' ∷ 'e' ∷ []) s) ≡ just (v , u) →
    printV v u ≡ 'f' ∷ ('a' ∷ 'l' ∷ 's' ∷ 'e' ∷ []) ++ u
  lemma eq with word ('a' ∷ 'l' ∷ 's' ∷ 'e' ∷ []) s
  lemma refl | just u = refl
  lemma ()   | nothing
dispatch-sound n c s eq | nothing | false | false | false with c ≟ '-' in t4
dispatch-sound n c s eq | nothing | false | false | false | true =
  trans (negative-sound s eq) (cong (_∷ s) (sym (≟-sound c '-' t4)))
dispatch-sound n c s eq | nothing | false | false | false | false with c ≟ '"' in t5
dispatch-sound n c s eq | nothing | false | false | false | false | true with parseStr s in p
dispatch-sound n c s refl | nothing | false | false | false | false | true | just (xs , u) =
  cong₂ _∷_ (sym (≟-sound c '"' t5)) (str-sound s p)
dispatch-sound n c s () | nothing | false | false | false | false | true | nothing
dispatch-sound n c s eq | nothing | false | false | false | false | false with c ≟ '[' in t6
dispatch-sound n c s eq | nothing | false | false | false | false | false | true =
  trans (array-sound n s eq) (cong (_∷ s) (sym (≟-sound c '[' t6)))
dispatch-sound n c s eq | nothing | false | false | false | false | false | false with c ≟ '{' in t7
dispatch-sound n c s eq | nothing | false | false | false | false | false | false | true =
  trans (object-sound n s eq) (cong (_∷ s) (sym (≟-sound c '{' t7)))
dispatch-sound n c s () | nothing | false | false | false | false | false | false | false

negative-sound []      ()
negative-sound (c ∷ s) eq with digitOf c in t
negative-sound (c ∷ s) eq | just d  = number-sound c s d true t eq
negative-sound (c ∷ s) () | nothing

array-sound n s eq with parseV n s in p
array-sound n s eq | nothing with emptyOr-sound ']' (array []) s eq
... | refl , q = cong ('[' ∷_) q
array-sound n s eq | just (w , u1) with parseElems n u1 in q
array-sound n s () | just (w , u1) | nothing
array-sound n s () | just (w , u1) | just (vs , [])
array-sound n s eq | just (w , u1) | just (vs , d ∷ u2) with ']' ≟ d in t
array-sound n s refl | just (w , u1) | just (vs , d ∷ u2) | true =
  cong ('[' ∷_) (trans (cong (λ k → printV w (printElems vs (k ∷ u2))) (≟-sound ']' d t))
                (trans (cong (printV w) (elems-sound n u1 q)) (value-sound n s p)))
array-sound n s () | just (w , u1) | just (vs , d ∷ u2) | false

elems-sound zero    s       refl = refl
elems-sound (suc n) []      refl = refl
elems-sound (suc n) (c ∷ s) eq with c ≟ ',' in t
elems-sound (suc n) (c ∷ s) refl | false = refl
elems-sound (suc n) (c ∷ s) eq   | true with parseV n s in p
elems-sound (suc n) (c ∷ s) ()   | true | nothing
elems-sound (suc n) (c ∷ s) eq   | true | just (w , u1) with parseElems n u1 in q
elems-sound (suc n) (c ∷ s) ()   | true | just (w , u1) | nothing
elems-sound (suc n) (c ∷ s) refl | true | just (w , u1) | just (ws , u2) =
  cong₂ _∷_ (sym (≟-sound c ',' t)) (trans (cong (printV w) (elems-sound n u1 q)) (value-sound n s p))

object-sound n s eq with parseMember n s in p
object-sound n s eq | nothing with emptyOr-sound '}' (object []) s eq
... | refl , q = cong ('{' ∷_) q
object-sound n s eq | just (m , u1) with parseMembers n u1 in q
object-sound n s () | just (m , u1) | nothing
object-sound n s () | just (m , u1) | just (ms , [])
object-sound n s eq | just (m , u1) | just (ms , d ∷ u2) with '}' ≟ d in t
object-sound n s refl | just (m , u1) | just (ms , d ∷ u2) | true =
  cong ('{' ∷_) (trans (cong (λ k → printMember m (printMembers ms (k ∷ u2))) (≟-sound '}' d t))
                (trans (cong (printMember m) (members-sound n u1 q)) (member-sound n s p)))
object-sound n s () | just (m , u1) | just (ms , d ∷ u2) | false

member-sound n []      ()
member-sound n (c ∷ s) eq with c ≟ '"' in t
member-sound n (c ∷ s) ()   | false
member-sound n (c ∷ s) eq   | true with parseStr s in p
member-sound n (c ∷ s) ()   | true | nothing
member-sound n (c ∷ s) ()   | true | just (k , [])
member-sound n (c ∷ s) eq   | true | just (k , d ∷ u1) with d ≟ ':' in t′
member-sound n (c ∷ s) ()   | true | just (k , d ∷ u1) | false
member-sound n (c ∷ s) eq   | true | just (k , d ∷ u1) | true with parseV n u1 in q
member-sound n (c ∷ s) ()   | true | just (k , d ∷ u1) | true | nothing
member-sound n (c ∷ s) refl | true | just (k , d ∷ u1) | true | just (w , u2) =
  cong₂ _∷_ (sym (≟-sound c '"' t))
    (trans (cong (λ x → printStr k ('"' ∷ x ∷ printV w u2)) (sym (≟-sound d ':' t′)))
    (trans (cong (λ x → printStr k ('"' ∷ d ∷ x)) (value-sound n u1 q)) (str-sound s p)))

members-sound zero    s       refl = refl
members-sound (suc n) []      refl = refl
members-sound (suc n) (c ∷ s) eq with c ≟ ',' in t
members-sound (suc n) (c ∷ s) refl | false = refl
members-sound (suc n) (c ∷ s) eq   | true with parseMember n s in p
members-sound (suc n) (c ∷ s) ()   | true | nothing
members-sound (suc n) (c ∷ s) eq   | true | just (m , u1) with parseMembers n u1 in q
members-sound (suc n) (c ∷ s) ()   | true | just (m , u1) | nothing
members-sound (suc n) (c ∷ s) refl | true | just (m , u1) | just (ms , u2) =
  cong₂ _∷_ (sym (≟-sound c ',' t)) (trans (cong (printMember m) (members-sound n u1 q)) (member-sound n s p))

-- The top-level parser: an accepted text is the printed form of its value.
parse-sound : ∀ s {v} → parse s ≡ just v → print v ≡ s
parse-sound s eq with parseV (length s) s in p
parse-sound s refl | just (v , []) = value-sound (length s) s p
parse-sound s ()   | just (v , _ ∷ _)
parse-sound s ()   | nothing

------------------------------------------------------------------------
-- Start from text. A successful parse gives a value and a certificate
-- that printing it reproduces the original spelling, including -0.

source : Input
source = primStringToList "[true,-0]"

answer : JSON
answer = array (bool true ∷ number true d0 [] ∷ [])

accepted : parse source ≡ just answer
accepted = refl

exact : print answer ≡ source
exact = parse-sound source accepted

trailing : parse (primStringToList "[true,-0]x") ≡ nothing
trailing = refl
