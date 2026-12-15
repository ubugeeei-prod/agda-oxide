module monadic_parser_combinators where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharEquality)
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Monadic parser combinators, and a context-sensitive format.
--
-- With bind, a parser can choose what to read next from what it has read.
-- Netstrings use this: `5:hello,` is a decimal length, a colon, exactly
-- that many arbitrary characters, and a comma. No context-free grammar
-- describes the set of netstrings, but three lines of `do` notation parse it.
--
-- Proved: the three monad laws pointwise on every input; that `count n p`
-- reads exactly `n` items; that the decimal printer and reader are inverse,
-- through a little-endian increment whose value is proved to be `suc`; that
-- the netstring decoder reads back the encoding of every character list,
-- including colons and commas in the payload, and leaves the rest of the
-- input untouched; and that a sequence of netstrings decodes to its list.
-- Computed only: a monadic expression parser that evaluates while parsing.

infixl 1 _>>=_ _>>_
infixl 3 _<|>_
infixr 4 _,_
infixr 5 _++_

record _×_ (A B : Set) : Set where
  constructor _,_
  field
    fst : A
    snd : B

Input : Set
Input = List Char

Parser : Set → Set
Parser A = Input → Maybe (A × Input)

------------------------------------------------------------------------
-- The parser monad

pure : ∀ {A} → A → Parser A
pure x s = just (x , s)

fail : ∀ {A} → Parser A
fail s = nothing

bindR : ∀ {A B : Set} → Maybe (A × Input) → (A → Parser B) → Maybe (B × Input)
bindR nothing        k = nothing
bindR (just (x , s)) k = k x s

_>>=_ : ∀ {A B} → Parser A → (A → Parser B) → Parser B
(p >>= k) s = bindR (p s) k

_>>_ : ∀ {A B} → Parser A → Parser B → Parser B
p >> q = p >>= λ _ → q

orElse : ∀ {A : Set} → Maybe (A × Input) → Parser A → Input → Maybe (A × Input)
orElse nothing  q s = q s
orElse (just r) q s = just r

_<|>_ : ∀ {A} → Parser A → Parser A → Parser A
(p <|> q) s = orElse (p s) q s

left-identity : ∀ {A B} (x : A) (f : A → Parser B) s → (pure x >>= f) s ≡ f x s
left-identity x f s = refl

right-identity : ∀ {A} (p : Parser A) s → (p >>= pure) s ≡ p s
right-identity p s with p s
... | nothing      = refl
... | just (x , r) = refl

associativity : ∀ {A B C} (p : Parser A) (f : A → Parser B) (g : B → Parser C) s →
  ((p >>= f) >>= g) s ≡ (p >>= λ x → f x >>= g) s
associativity p f g s with p s
... | nothing      = refl
... | just (x , r) = refl

-- Basic parsers.
item : Parser Char
item []      = nothing
item (c ∷ s) = just (c , s)

char : Char → Parser Char
char c []      = nothing
char c (d ∷ s) with primCharEquality c d
... | true  = just (d , s)
... | false = nothing

-- Read exactly `n` items.
count : ∀ {A} → Nat → Parser A → Parser (List A)
count zero    p = pure []
count (suc n) p = do
  x  ← p
  xs ← count n p
  pure (x ∷ xs)

-- The longest prefix whose characters a partial map accepts. It never
-- fails and recurses on the input, so it needs no fuel.
munch′ : ∀ {A : Set} → (Char → Maybe A) → Input → List A × Input
munch′ f []      = [] , []
munch′ f (c ∷ s) with f c
... | nothing = [] , c ∷ s
... | just x  with munch′ f s
...   | xs , u = x ∷ xs , u

munch : ∀ {A} → (Char → Maybe A) → Parser (List A)
munch f s = just (munch′ f s)

nonEmpty : ∀ {A} → List A → Parser (List A)
nonEmpty []       = fail
nonEmpty (x ∷ xs) = pure (x ∷ xs)

munch1 : ∀ {A} → (Char → Maybe A) → Parser (List A)
munch1 f = munch f >>= nonEmpty

------------------------------------------------------------------------
-- Decimal numerals

data Digit : Set where
  d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Digit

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

digitValue : Digit → Nat
digitValue d0 = 0
digitValue d1 = 1
digitValue d2 = 2
digitValue d3 = 3
digitValue d4 = 4
digitValue d5 = 5
digitValue d6 = 6
digitValue d7 = 7
digitValue d8 = 8
digitValue d9 = 9

digitOf : Char → Maybe Digit
digitOf c with primCharEquality c '0'
... | true = just d0
... | false with primCharEquality c '1'
...   | true = just d1
...   | false with primCharEquality c '2'
...     | true = just d2
...     | false with primCharEquality c '3'
...       | true = just d3
...       | false with primCharEquality c '4'
...         | true = just d4
...         | false with primCharEquality c '5'
...           | true = just d5
...           | false with primCharEquality c '6'
...             | true = just d6
...             | false with primCharEquality c '7'
...               | true = just d7
...               | false with primCharEquality c '8'
...                 | true = just d8
...                 | false with primCharEquality c '9'
...                   | true  = just d9
...                   | false = nothing

foldl : ∀ {A B : Set} → (A → B → A) → A → List B → A
foldl f z []       = z
foldl f z (x ∷ xs) = foldl f (f z x) xs

step : Nat → Digit → Nat
step n d = n * 10 + digitValue d

-- Reading is most significant digit first.
natural : Parser Nat
natural = do
  ds ← munch1 digitOf
  pure (foldl step 0 ds)

-- Writing counts in little-endian decimal: `digits n` is `n` increments
-- of zero, and its reversal is printed in front of a continuation.
inc : List Digit → List Digit
inc []        = d1 ∷ []
inc (d0 ∷ ds) = d1 ∷ ds
inc (d1 ∷ ds) = d2 ∷ ds
inc (d2 ∷ ds) = d3 ∷ ds
inc (d3 ∷ ds) = d4 ∷ ds
inc (d4 ∷ ds) = d5 ∷ ds
inc (d5 ∷ ds) = d6 ∷ ds
inc (d6 ∷ ds) = d7 ∷ ds
inc (d7 ∷ ds) = d8 ∷ ds
inc (d8 ∷ ds) = d9 ∷ ds
inc (d9 ∷ ds) = d0 ∷ inc ds

digits : Nat → List Digit
digits zero    = d0 ∷ []
digits (suc n) = inc (digits n)

revChars : List Digit → Input → Input
revChars []       s = s
revChars (d ∷ ds) s = revChars ds (digitChar d ∷ s)

showNat : Nat → Input → Input
showNat n = revChars (digits n)

------------------------------------------------------------------------
-- Arithmetic lemmas

cong : ∀ {A B : Set} (f : A → B) {x y} → x ≡ y → f x ≡ f y
cong f refl = refl

sym : ∀ {A : Set} {x y : A} → x ≡ y → y ≡ x
sym refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

+-zero : ∀ n → n + 0 ≡ n
+-zero zero    = refl
+-zero (suc n) = cong suc (+-zero n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

+-comm : ∀ m n → m + n ≡ n + m
+-comm zero    n = sym (+-zero n)
+-comm (suc m) n = trans (cong suc (+-comm m n)) (sym (+-suc n m))

+-assoc : ∀ a b c → (a + b) + c ≡ a + (b + c)
+-assoc zero    b c = refl
+-assoc (suc a) b c = cong suc (+-assoc a b c)

*-zero : ∀ n → n * 0 ≡ 0
*-zero zero    = refl
*-zero (suc n) = *-zero n

*-suc : ∀ m n → m * suc n ≡ m + m * n
*-suc zero    n = refl
*-suc (suc m) n =
  cong suc (trans (cong (n +_) (*-suc m n))
           (trans (sym (+-assoc n m (m * n)))
           (trans (cong (_+ m * n) (+-comm n m)) (+-assoc m n (m * n)))))

*-comm : ∀ m n → m * n ≡ n * m
*-comm zero    n = sym (*-zero n)
*-comm (suc m) n = trans (cong (n +_) (*-comm m n)) (sym (*-suc n m))

------------------------------------------------------------------------
-- The decimal round trip

value : List Digit → Nat
value []       = 0
value (d ∷ ds) = digitValue d + 10 * value ds

value-inc : ∀ ds → value (inc ds) ≡ suc (value ds)
value-inc []        = refl
value-inc (d0 ∷ ds) = refl
value-inc (d1 ∷ ds) = refl
value-inc (d2 ∷ ds) = refl
value-inc (d3 ∷ ds) = refl
value-inc (d4 ∷ ds) = refl
value-inc (d5 ∷ ds) = refl
value-inc (d6 ∷ ds) = refl
value-inc (d7 ∷ ds) = refl
value-inc (d8 ∷ ds) = refl
value-inc (d9 ∷ ds) rewrite value-inc ds = *-suc 10 (value ds)

value-digits : ∀ n → value (digits n) ≡ n
value-digits zero    = refl
value-digits (suc n) = trans (value-inc (digits n)) (cong suc (value-digits n))

revApp : ∀ {A : Set} → List A → List A → List A
revApp []       ys = ys
revApp (x ∷ xs) ys = revApp xs (x ∷ ys)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

revApp-++ : ∀ {A : Set} (xs ys : List A) → revApp xs ys ≡ revApp xs [] ++ ys
revApp-++ []       ys = refl
revApp-++ (x ∷ xs) ys =
  trans (revApp-++ xs (x ∷ ys)) (sym (trans (cong (_++ ys) (revApp-++ xs (x ∷ []))) (++-assoc (revApp xs []) (x ∷ []) ys)))
  where
  ++-assoc : ∀ {A : Set} (as bs cs : List A) → (as ++ bs) ++ cs ≡ as ++ (bs ++ cs)
  ++-assoc []       bs cs = refl
  ++-assoc (a ∷ as) bs cs = cong (a ∷_) (++-assoc as bs cs)

foldl-++ : ∀ {A B : Set} (f : A → B → A) z xs ys → foldl f z (xs ++ ys) ≡ foldl f (foldl f z xs) ys
foldl-++ f z []       ys = refl
foldl-++ f z (x ∷ xs) ys = foldl-++ f (f z x) xs ys

-- Reading the reversed little-endian digits gives their value.
read-reverse : ∀ ds → foldl step 0 (revApp ds []) ≡ value ds
read-reverse []       = refl
read-reverse (d ∷ ds) =
  trans (cong (foldl step 0) (revApp-++ ds (d ∷ [])))
  (trans (foldl-++ step 0 (revApp ds []) (d ∷ []))
  (trans (cong (λ n → n * 10 + digitValue d) (read-reverse ds))
         (trans (+-comm (value ds * 10) (digitValue d))
                (cong (digitValue d +_) (*-comm (value ds) 10)))))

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

munch-revChars : ∀ ds t {ys u} → munch′ digitOf t ≡ (ys , u) →
  munch′ digitOf (revChars ds t) ≡ (revApp ds ys , u)
munch-revChars []       t eq = eq
munch-revChars (d ∷ ds) t {ys} {u} eq = munch-revChars ds (digitChar d ∷ t) lemma
  where
  lemma : munch′ digitOf (digitChar d ∷ t) ≡ (d ∷ ys , u)
  lemma rewrite digitOf-char d | eq = refl

-- `digits n` is never empty, so `munch1` accepts the printed form.
data NonEmpty : List Digit → Set where
  cons : ∀ d ds → NonEmpty (d ∷ ds)

inc-nonempty : ∀ ds → NonEmpty (inc ds)
inc-nonempty []        = cons d1 []
inc-nonempty (d0 ∷ ds) = cons d1 ds
inc-nonempty (d1 ∷ ds) = cons d2 ds
inc-nonempty (d2 ∷ ds) = cons d3 ds
inc-nonempty (d3 ∷ ds) = cons d4 ds
inc-nonempty (d4 ∷ ds) = cons d5 ds
inc-nonempty (d5 ∷ ds) = cons d6 ds
inc-nonempty (d6 ∷ ds) = cons d7 ds
inc-nonempty (d7 ∷ ds) = cons d8 ds
inc-nonempty (d8 ∷ ds) = cons d9 ds
inc-nonempty (d9 ∷ ds) = cons d0 (inc ds)

digits-nonempty′ : ∀ n → NonEmpty (digits n)
digits-nonempty′ zero    = cons d0 []
digits-nonempty′ (suc n) = inc-nonempty (digits n)

nonEmpty-revApp : ∀ ds → NonEmpty ds → ∀ s → nonEmpty (revApp ds []) s ≡ just (revApp ds [] , s)
nonEmpty-revApp (d ∷ ds) (cons .d .ds) s rewrite revApp-++ ds (d ∷ []) = lemma (revApp ds [])
  where
  lemma : ∀ xs → nonEmpty (xs ++ (d ∷ [])) s ≡ just (xs ++ (d ∷ []) , s)
  lemma []       = refl
  lemma (x ∷ xs) = refl

munch-stop : ∀ c s → digitOf c ≡ nothing → munch′ digitOf (c ∷ s) ≡ ([] , c ∷ s)
munch-stop c s eq rewrite eq = refl

-- The reader inverts the printer when a non-digit follows.
natural-show : ∀ n c s → digitOf c ≡ nothing → natural (showNat n (c ∷ s)) ≡ just (n , c ∷ s)
natural-show n c s nd
  rewrite munch-revChars (digits n) (c ∷ s) {[]} {c ∷ s} (munch-stop c s nd)
        | nonEmpty-revApp (digits n) (digits-nonempty′ n) (c ∷ s)
        | read-reverse (digits n)
        | value-digits n = refl

------------------------------------------------------------------------
-- Netstrings

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- `encode xs r` writes the netstring of `xs` in front of `r`.
encode : Input → Input → Input
encode xs r = showNat (length xs) (':' ∷ (xs ++ (',' ∷ r)))

netstring : Parser Input
netstring = do
  n  ← natural
  char ':'
  xs ← count n item
  char ','
  pure xs

count-item : ∀ xs r → count (length xs) item (xs ++ r) ≡ just (xs , r)
count-item []       r = refl
count-item (x ∷ xs) r rewrite count-item xs r = refl

-- The decoder reads back every payload, whatever characters it holds,
-- and leaves the rest of the input as it was.
netstring-encode : ∀ xs r → netstring (encode xs r) ≡ just (xs , r)
netstring-encode xs r
  rewrite natural-show (length xs) ':' (xs ++ (',' ∷ r)) refl
        | count-item xs (',' ∷ r) = refl

-- A sequence of netstrings, read until the input runs out of them.
encodeAll : List Input → Input
encodeAll []         = []
encodeAll (xs ∷ xss) = encode xs (encodeAll xss)

manyN : ∀ {A} → Nat → Parser A → Parser (List A)
manyN zero    p = pure []
manyN (suc n) p = (do x ← p ; xs ← manyN n p ; pure (x ∷ xs)) <|> pure []

decodeAll : Input → Maybe (List Input)
decodeAll s with manyN (length s) netstring s
... | just (xss , []) = just xss
... | _               = nothing

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

-- The empty input holds no netstring.
netstring-empty : netstring [] ≡ nothing
netstring-empty = refl

manyN-encodeAll : ∀ xss {k} → length xss ≤ k → manyN k netstring (encodeAll xss) ≡ just (xss , [])
manyN-encodeAll []         {zero}  p = refl
manyN-encodeAll []         {suc k} p = refl
manyN-encodeAll (xs ∷ xss) {suc k} (s≤s p)
  rewrite netstring-encode xs (encodeAll xss)
        | manyN-encodeAll xss p = refl

length-++ : ∀ {A : Set} (xs ys : List A) → length ys ≤ length (xs ++ ys)
length-++ []       ys = ≤-refl
length-++ (x ∷ xs) ys = ≤-step (length-++ xs ys)

length-revChars : ∀ ds s → length s ≤ length (revChars ds s)
length-revChars []       s = ≤-refl
length-revChars (d ∷ ds) s = ≤-trans (≤-step ≤-refl) (length-revChars ds (digitChar d ∷ s))

length-encode : ∀ xs r → suc (length r) ≤ length (encode xs r)
length-encode xs r =
  ≤-trans (s≤s (≤-trans (≤-step ≤-refl) (length-++ xs (',' ∷ r))))
          (length-revChars (digits (length xs)) (':' ∷ (xs ++ (',' ∷ r))))

count-length : ∀ xss → length xss ≤ length (encodeAll xss)
count-length []         = z≤n
count-length (xs ∷ xss) = ≤-trans (s≤s (count-length xss)) (length-encode xs (encodeAll xss))

decode-encode : ∀ xss → decodeAll (encodeAll xss) ≡ just xss
decode-encode xss rewrite manyN-encodeAll xss (count-length xss) = refl

------------------------------------------------------------------------
-- Computed examples

chars : String → Input
chars = primStringToList

hello : encode (chars "hello") [] ≡ chars "5:hello,"
hello = refl

-- Twelve characters need a two-digit length.
twelve : encode (chars "a:b,c:d,e:f,") [] ≡ chars "12:a:b,c:d,e:f,,"
twelve = refl

-- A wrong length is rejected, because the comma is not where it should be.
wrong-length : decodeAll (chars "4:hello,") ≡ nothing
wrong-length = refl

several : decodeAll (chars "3:abc,0:,2:,,,") ≡ just (chars "abc" ∷ [] ∷ chars ",," ∷ [])
several = refl

-- A monadic expression parser that evaluates as it reads. Each loop
-- consumes an operator, so the input length bounds the rounds.
chainl : Nat → Parser Nat → Parser (Nat → Nat → Nat) → Nat → Parser Nat
chainl zero    p op x = pure x
chainl (suc n) p op x = (do f ← op ; y ← p ; chainl n p op (f x y)) <|> pure x

sumP : Nat → Parser Nat
sumP zero    = fail
sumP (suc n) = do x ← product ; chainl n product plus x
  where
  plus : Parser (Nat → Nat → Nat)
  plus = char '+' >> pure _+_
  atom : Parser Nat
  atom = natural <|> (do char '(' ; v ← sumP n ; char ')' ; pure v)
  product : Parser Nat
  product = do x ← atom ; chainl n atom (char '*' >> pure _*_) x

calc : String → Maybe Nat
calc t with sumP (length (chars t)) (chars t)
... | just (v , []) = just v
... | _             = nothing

calc-precedence : calc "2+3*4" ≡ just 14
calc-precedence = refl

calc-nested : calc "(1+2)*(3+4)*10" ≡ just 210
calc-nested = refl
