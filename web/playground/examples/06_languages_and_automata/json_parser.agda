module json_parser where

open import Agda.Builtin.Nat using (Nat; zero; suc; _==_; _<_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharToNat)
open import Agda.Builtin.Char.Properties using (primCharToNatInjective)
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Equality using (_≡_; refl)

-- A JSON parser that reads every printed value back exactly.
--
-- The value type is lossless: a number keeps its sign and its digit
-- sequence, and a string keeps each character together with the way it
-- was written, plain or as one of the escapes \" \\ \/ \b \f \n \r \t.
-- The printer writes compact JSON with no whitespace.
--
-- For every value v, the parser reads the printed v back and stops
-- exactly where the printed text ends, provided the next character is
-- not a digit (a number would otherwise run on). In particular,
-- parse (print v) ≡ just v. The companion json_soundness lesson proves
-- the other direction for the same parser and printer.
--
-- Not supported: whitespace between tokens, fractions and exponents, and
-- \u escapes. The parser takes fuel for nesting; `parse` passes the input
-- length, which is proved to be enough.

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

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

max : Nat → Nat → Nat
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

max-l : ∀ m n → m ≤ max m n
max-l zero    n       = z≤n
max-l (suc m) zero    = ≤-refl
max-l (suc m) (suc n) = s≤s (max-l m n)

max-r : ∀ m n → n ≤ max m n
max-r zero    n       = ≤-refl
max-r (suc m) zero    = z≤n
max-r (suc m) (suc n) = s≤s (max-r m n)

max-lub : ∀ {m n k} → m ≤ k → n ≤ k → max m n ≤ k
max-lub {zero}  p       q       = q
max-lub {suc m} {zero}  p q     = p
max-lub {suc m} {suc n} (s≤s p) (s≤s q) = s≤s (max-lub p q)

------------------------------------------------------------------------
-- Round trip

-- The nesting the parser needs fuel for.
size    : JSON → Nat
sizes   : List JSON → Nat
msizes  : List Member → Nat

size (array vs)  = sizes vs
size (object ms) = msizes ms
size _           = zero

sizes []       = zero
sizes (v ∷ vs) = suc (max (size v) (sizes vs))

msizes []             = zero
msizes ((k ↦ v) ∷ ms) = suc (max (size v) (msizes ms))

-- After a value, the parser must not see a digit.
data Stop : Input → Set where
  end      : Stop []
  nondigit : ∀ {c s} → digitOf c ≡ nothing → Stop (c ∷ s)

stop-munch : ∀ {s} → Stop s → munch s ≡ ([] , s)
stop-munch end          = refl
stop-munch (nondigit e) rewrite e = refl

digitOf-char : ∀ d → digitOf (digitChar d) ≡ just d
digitOf-char d0 = refl
digitOf-char d1 = refl
digitOf-char d2 = refl
digitOf-char d3 = refl
digitOf-char d4 = refl
digitOf-char d5 = refl
digitOf-char d6 = refl
digitOf-char d7 = refl
digitOf-char d8 = refl
digitOf-char d9 = refl

munch-print : ∀ ds r → Stop r → munch (printDigits ds r) ≡ (ds , r)
munch-print []       r st = stop-munch st
munch-print (d ∷ ds) r st rewrite digitOf-char d | munch-print ds r st = refl

plain-print : ∀ c (p : T (isPlain c)) s →
  classify c (isPlain c) refl s ≡ consR (plain c p) (parseStr s)
plain-print c p s = go (isPlain c) refl p
  where
  go : (b : Bool) (e : isPlain c ≡ b) → T b → classify c b e s ≡ consR (plain c p) (parseStr s)
  go true  e q = cong (λ q′ → consR (plain c q′) (parseStr s)) (T-unique (isPlain c) (fromEq e) p)
  go false e ()

str-print : ∀ xs r → parseStr (printStr xs ('"' ∷ r)) ≡ just (xs , r)
str-print []                r = refl
str-print (plain c p ∷ xs)  r rewrite plain-print c p (printStr xs ('"' ∷ r)) | str-print xs r = refl
str-print (dquote ∷ xs)      r rewrite str-print xs r = refl
str-print (backslash ∷ xs)  r rewrite str-print xs r = refl
str-print (slash ∷ xs)      r rewrite str-print xs r = refl
str-print (backspace ∷ xs)  r rewrite str-print xs r = refl
str-print (formfeed ∷ xs)   r rewrite str-print xs r = refl
str-print (newline ∷ xs)    r rewrite str-print xs r = refl
str-print (return ∷ xs)     r rewrite str-print xs r = refl
str-print (tab ∷ xs)        r rewrite str-print xs r = refl

-- A closing bracket is never the start of a value.
no-value-close : ∀ n r → parseV n (']' ∷ r) ≡ nothing
no-value-close zero    r = refl
no-value-close (suc n) r = refl

stop-elems : ∀ vs c r → Stop (c ∷ r) → Stop (printElems vs (c ∷ r))
stop-elems []       c r st = st
stop-elems (v ∷ vs) c r st = nondigit refl

stop-members : ∀ ms c r → Stop (c ∷ r) → Stop (printMembers ms (c ∷ r))
stop-members []       c r st = st
stop-members (m ∷ ms) c r st = nondigit refl

-- With enough fuel the parser reads every printed value back.
value-print   : ∀ v r {n} → suc (size v) ≤ n → Stop r → parseV n (printV v r) ≡ just (v , r)
elems-print   : ∀ vs c r {n} → suc (sizes vs) ≤ n → Stop (c ∷ r) → (c ≟ ',') ≡ false →
  parseElems n (printElems vs (c ∷ r)) ≡ just (vs , c ∷ r)
members-print : ∀ ms c r {n} → suc (msizes ms) ≤ n → Stop (c ∷ r) → (c ≟ ',') ≡ false →
  parseMembers n (printMembers ms (c ∷ r)) ≡ just (ms , c ∷ r)

value-print null           r {suc n} p st = refl
value-print (bool true)    r {suc n} p st = refl
value-print (bool false)   r {suc n} p st = refl
value-print (number false d ds) r {suc n} p st
  rewrite digitOf-char d | munch-print ds r st = refl
value-print (number true d ds) r {suc n} p st
  rewrite digitOf-char d | munch-print ds r st = refl
value-print (string xs)    r {suc n} p st rewrite str-print xs r = refl
value-print (array [])     r {suc n} p st rewrite no-value-close n r = refl
value-print (array (v ∷ vs)) r {suc n} (s≤s p) st
  rewrite value-print v (printElems vs (']' ∷ r))
                      (≤-trans (s≤s (max-l (size v) (sizes vs))) p) (stop-elems vs ']' r (nondigit refl))
        | elems-print vs ']' r (≤-trans (s≤s (max-r (size v) (sizes vs))) p) (nondigit refl) refl = refl
value-print (object [])    r {suc n} p st = refl
value-print (object ((k ↦ v) ∷ ms)) r {suc n} (s≤s p) st
  rewrite str-print k (':' ∷ printV v (printMembers ms ('}' ∷ r)))
        | value-print v (printMembers ms ('}' ∷ r))
                      (≤-trans (s≤s (max-l (size v) (msizes ms))) p) (stop-members ms '}' r (nondigit refl))
        | members-print ms '}' r (≤-trans (s≤s (max-r (size v) (msizes ms))) p) (nondigit refl) refl = refl

elems-print []       c r {zero}  p st nc = refl
elems-print []       c r {suc n} p st nc rewrite nc = refl
elems-print (v ∷ vs) c r {suc n} (s≤s p) st nc
  rewrite value-print v (printElems vs (c ∷ r))
                      (≤-trans (s≤s (max-l (size v) (sizes vs))) p) (stop-elems vs c r st)
        | elems-print vs c r (≤-trans (s≤s (max-r (size v) (sizes vs))) p) st nc = refl

members-print []                c r {zero}  p st nc = refl
members-print []                c r {suc n} p st nc rewrite nc = refl
members-print ((k ↦ v) ∷ ms)    c r {suc n} (s≤s p) st nc
  rewrite str-print k (':' ∷ printV v (printMembers ms (c ∷ r)))
        | value-print v (printMembers ms (c ∷ r))
                      (≤-trans (s≤s (max-l (size v) (msizes ms))) p) (stop-members ms c r st)
        | members-print ms c r (≤-trans (s≤s (max-r (size v) (msizes ms))) p) st nc = refl

-- The input length is always enough fuel.
len-str : ∀ xs r → length r ≤ length (printStr xs r)
len-str []                r = ≤-refl
len-str (plain c p ∷ xs)  r = ≤-step (len-str xs r)
len-str (dquote ∷ xs)      r = ≤-step (≤-step (len-str xs r))
len-str (backslash ∷ xs)  r = ≤-step (≤-step (len-str xs r))
len-str (slash ∷ xs)      r = ≤-step (≤-step (len-str xs r))
len-str (backspace ∷ xs)  r = ≤-step (≤-step (len-str xs r))
len-str (formfeed ∷ xs)   r = ≤-step (≤-step (len-str xs r))
len-str (newline ∷ xs)    r = ≤-step (≤-step (len-str xs r))
len-str (return ∷ xs)     r = ≤-step (≤-step (len-str xs r))
len-str (tab ∷ xs)        r = ≤-step (≤-step (len-str xs r))

len-digits : ∀ ds r → length r ≤ length (printDigits ds r)
len-digits []       r = ≤-refl
len-digits (d ∷ ds) r = ≤-step (len-digits ds r)

-- Every printed value is at least one character long.
len-value   : ∀ v r → suc (size v) ≤ length (printV v r) × length r ≤ length (printV v r)
len-elems   : ∀ vs c r → suc (sizes vs) ≤ length (printElems vs (c ∷ r))
len-elems′  : ∀ vs r → length r ≤ length (printElems vs r)
len-members : ∀ ms c r → suc (msizes ms) ≤ length (printMembers ms (c ∷ r))
len-members′ : ∀ ms r → length r ≤ length (printMembers ms r)
len-member  : ∀ k v r → suc (size v) ≤ length (printMember (k ↦ v) r) × length r ≤ length (printMember (k ↦ v) r)

len-value null r = s≤s z≤n , ≤-step (≤-step (≤-step (≤-step ≤-refl)))
len-value (bool true) r = s≤s z≤n , ≤-step (≤-step (≤-step (≤-step ≤-refl)))
len-value (bool false) r = s≤s z≤n , ≤-step (≤-step (≤-step (≤-step (≤-step ≤-refl))))
len-value (number false d ds) r = s≤s z≤n , ≤-step (len-digits ds r)
len-value (number true d ds) r = s≤s z≤n , ≤-step (≤-step (len-digits ds r))
len-value (string xs) r = s≤s z≤n , ≤-step (≤-trans (≤-step ≤-refl) (len-str xs ('"' ∷ r)))
len-value (array []) r = s≤s z≤n , ≤-step (≤-step ≤-refl)
len-value (array (v ∷ vs)) r with len-value v (printElems vs (']' ∷ r))
... | p , q = s≤s (max-lub p (≤-trans (len-elems vs ']' r) q))
            , ≤-step (≤-trans (≤-trans (≤-step ≤-refl) (len-elems′ vs (']' ∷ r))) q)
len-value (object []) r = s≤s z≤n , ≤-step (≤-step ≤-refl)
len-value (object ((k ↦ v) ∷ ms)) r with len-member k v (printMembers ms ('}' ∷ r))
... | p , q = s≤s (max-lub p (≤-trans (len-members ms '}' r) q))
            , ≤-step (≤-trans (≤-trans (≤-step ≤-refl) (len-members′ ms ('}' ∷ r))) q)

len-member k v r with len-value v r
... | p , q = ≤-trans p (≤-step (≤-trans (≤-step (≤-step ≤-refl)) (len-str k ('"' ∷ ':' ∷ printV v r))))
            , ≤-trans q (≤-step (≤-trans (≤-step (≤-step ≤-refl)) (len-str k ('"' ∷ ':' ∷ printV v r))))

len-elems []       c r = s≤s z≤n
len-elems (v ∷ vs) c r with len-value v (printElems vs (c ∷ r))
... | p , q = s≤s (max-lub p (≤-trans (len-elems vs c r) q))

len-elems′ []       r = ≤-refl
len-elems′ (v ∷ vs) r = ≤-step (≤-trans (len-elems′ vs r) (_×_.snd (len-value v (printElems vs r))))

len-members []             c r = s≤s z≤n
len-members ((k ↦ v) ∷ ms) c r with len-member k v (printMembers ms (c ∷ r))
... | p , q = s≤s (max-lub p (≤-trans (len-members ms c r) q))

len-members′ []             r = ≤-refl
len-members′ ((k ↦ v) ∷ ms) r =
  ≤-step (≤-trans (len-members′ ms r) (_×_.snd (len-member k v (printMembers ms r))))

-- The parser inverts the printer.
parse-print : ∀ v → parse (print v) ≡ just v
parse-print v rewrite value-print v [] (_×_.fst (len-value v [])) end = refl

------------------------------------------------------------------------
-- Computed examples

chars : String → Input
chars = primStringToList

-- Text as string characters: plain where possible, otherwise the short
-- escape. A control character without a short escape would need \u, which
-- is not supported, so it becomes a question mark.
escapeOf : Char → SChar
escapeOf c with c ≟ '"'
... | true = dquote
... | false with c ≟ '\\'
...   | true = backslash
...   | false with c ≟ '\n'
...     | true = newline
...     | false with c ≟ '\t'
...       | true = tab
...       | false with c ≟ '\r'
...         | true  = return
...         | false = plain '?' tt

toSChar : (c : Char) (b : Bool) → isPlain c ≡ b → SChar
toSChar c true  e = plain c (fromEq e)
toSChar c false e = escapeOf c

text : String → List SChar
text t = go (chars t)
  where
  go : Input → List SChar
  go []      = []
  go (c ∷ s) = toSChar c (isPlain c) refl ∷ go s

sample : JSON
sample = object (  (text "name" ↦ string (text "ag2o"))
                 ∷ (text "tags" ↦ array (bool true ∷ null ∷ number true d4 (d2 ∷ []) ∷ []))
                 ∷ (text "q" ↦ string (text "\"\n"))
                 ∷ [])

printed : print sample ≡ chars "{\"name\":\"ag2o\",\"tags\":[true,null,-42],\"q\":\"\\\"\\n\"}"
printed = refl

reparsed : parse (print sample) ≡ just sample
reparsed = parse-print sample

-- Whitespace, trailing commas and unbalanced brackets are rejected.
spaces : parse (chars "[1, 2]") ≡ nothing
spaces = refl

trailing-comma : parse (chars "[1,2,]") ≡ nothing
trailing-comma = refl

unbalanced : parse (chars "[[1]") ≡ nothing
unbalanced = refl
