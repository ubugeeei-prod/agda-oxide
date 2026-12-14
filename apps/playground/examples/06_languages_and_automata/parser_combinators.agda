module parser_combinators where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Char using (Char; primCharEquality)
open import Agda.Builtin.String using (String; primStringToList)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Applicative parser combinators over lists of characters.
--
-- A parser reads a prefix of its input and returns a result with the rest,
-- or fails. Choice is ordered: `p <|> q` tries `q` only when `p` fails, as
-- in parsing expression grammars, so every parser has at most one result.
-- Repetition and recursive grammars take a fuel bound; the entry points
-- pass the input length, which is enough because each round consumes input.
--
-- Proved: the applicative laws and the laws of ordered choice, pointwise on
-- every input; and a round-trip theorem for a grammar of fully
-- parenthesised arithmetic: for every expression `e` and every rest `r`,
-- the parser reads the printed `e` back and leaves exactly `r`. The entry
-- point `parse` therefore inverts `print` on every expression.
-- Computed only: a precedence parser built with `chainl1`, which evaluates
-- `2+3*4` to 14 and `(2+3)*4` to 20.

infixl 4 _<*>_ _<*_ _*>_ _<$>_ _<$_
infixl 3 _<|>_
infixr 4 _,_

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
-- Combinators

pure : ∀ {A} → A → Parser A
pure x s = just (x , s)

fail : ∀ {A} → Parser A
fail s = nothing

-- The helpers match on the result of the first parser, so proofs can
-- follow the same case split.
mapR : ∀ {A B : Set} → (A → B) → Maybe (A × Input) → Maybe (B × Input)
mapR f nothing         = nothing
mapR f (just (x , s))  = just (f x , s)

seq : ∀ {A B : Set} → Maybe ((A → B) × Input) → Parser A → Maybe (B × Input)
seq nothing        px = nothing
seq (just (f , s)) px = mapR f (px s)

_<*>_ : ∀ {A B} → Parser (A → B) → Parser A → Parser B
(pf <*> px) s = seq (pf s) px

orElse : ∀ {A : Set} → Maybe (A × Input) → Parser A → Input → Maybe (A × Input)
orElse nothing  q s = q s
orElse (just r) q s = just r

_<|>_ : ∀ {A} → Parser A → Parser A → Parser A
(p <|> q) s = orElse (p s) q s

_<$>_ : ∀ {A B} → (A → B) → Parser A → Parser B
f <$> p = pure f <*> p

_<$_ : ∀ {A B} → A → Parser B → Parser A
x <$ p = (λ _ → x) <$> p

_<*_ : ∀ {A B} → Parser A → Parser B → Parser A
p <* q = (λ x _ → x) <$> p <*> q

_*>_ : ∀ {A B} → Parser A → Parser B → Parser B
p *> q = (λ _ y → y) <$> p <*> q

-- One character satisfying a test.
satisfy : (Char → Bool) → Parser Char
satisfy t []      = nothing
satisfy t (c ∷ s) with t c
... | true  = just (c , s)
... | false = nothing

char : Char → Parser Char
char c = satisfy (primCharEquality c)

-- Zero or more repetitions, with at most `n` rounds.
manyN : ∀ {A} → Nat → Parser A → Parser (List A)
manyN zero    p = pure []
manyN (suc n) p = (_∷_ <$> p <*> manyN n p) <|> pure []

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

many : ∀ {A} → Parser A → Parser (List A)
many p s = manyN (length s) p s

many1 : ∀ {A} → Parser A → Parser (List A)
many1 p = _∷_ <$> p <*> many p

foldl : ∀ {A B : Set} → (A → B → A) → A → List B → A
foldl f z []       = z
foldl f z (x ∷ xs) = foldl f (f z x) xs

-- A left-associative chain `p op p op p …`, built without bind.
chainl1 : ∀ {A} → Parser A → Parser (A → A → A) → Parser A
chainl1 p op = foldl (λ x k → k x) <$> p <*> many ((λ f y x → f x y) <$> op <*> p)

------------------------------------------------------------------------
-- The applicative laws, pointwise.

id : ∀ {A : Set} → A → A
id x = x

_∘_ : ∀ {A B C : Set} → (B → C) → (A → B) → A → C
(f ∘ g) x = f (g x)

identity : ∀ {A} (p : Parser A) s → (pure id <*> p) s ≡ p s
identity p s with p s
... | nothing      = refl
... | just (x , r) = refl

homomorphism : ∀ {A B} (f : A → B) x s → (pure f <*> pure x) s ≡ pure (f x) s
homomorphism f x s = refl

interchange : ∀ {A B} (u : Parser (A → B)) y s →
  (u <*> pure y) s ≡ (pure (λ f → f y) <*> u) s
interchange u y s with u s
... | nothing      = refl
... | just (f , r) = refl

composition : ∀ {A B C} (u : Parser (B → C)) (v : Parser (A → B)) (w : Parser A) s →
  (pure _∘_ <*> u <*> v <*> w) s ≡ (u <*> (v <*> w)) s
composition u v w s with u s
... | nothing       = refl
... | just (f , s1) with v s1
...   | nothing       = refl
...   | just (g , s2) with w s2
...     | nothing      = refl
...     | just (x , r) = refl

-- Ordered choice is a monoid with `fail` as its unit, and a parser that
-- cannot fail absorbs everything after it.
fail-left : ∀ {A} (p : Parser A) s → (fail <|> p) s ≡ p s
fail-left p s = refl

fail-right : ∀ {A} (p : Parser A) s → (p <|> fail) s ≡ p s
fail-right p s with p s
... | nothing = refl
... | just r  = refl

choice-assoc : ∀ {A} (p q r : Parser A) s → ((p <|> q) <|> r) s ≡ (p <|> (q <|> r)) s
choice-assoc p q r s with p s
... | just x  = refl
... | nothing with q s
...   | just y  = refl
...   | nothing = refl

pure-left : ∀ {A} (x : A) (p : Parser A) s → (pure x <|> p) s ≡ pure x s
pure-left x p s = refl

-- Failure propagates through sequencing from the left.
fail-seq : ∀ {A B} (p : Parser A) s → (fail {A → B} <*> p) s ≡ fail s
fail-seq p s = refl

------------------------------------------------------------------------
-- A grammar of fully parenthesised arithmetic.
--
--   expr ::= digit | '(' expr op expr ')'
--   op   ::= '+' | '*'

data Digit : Set where
  d0 d1 d2 d3 d4 d5 d6 d7 d8 d9 : Digit

data Op : Set where
  plus times : Op

data Expr : Set where
  lit  : Digit → Expr
  node : Op → Expr → Expr → Expr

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

opChar : Op → Char
opChar plus  = '+'
opChar times = '*'

-- The printer writes in front of a continuation, so the printed form of a
-- subterm is followed by the rest of the text without appending.
printS : Expr → Input → Input
printS (lit d)      r = digitChar d ∷ r
printS (node o a b) r = '(' ∷ printS a (opChar o ∷ printS b (')' ∷ r))

print : Expr → Input
print e = printS e []

-- Reading a digit tests the ten digit characters in turn.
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

digit : Parser Digit
digit []      = nothing
digit (c ∷ s) with digitOf c
... | just d  = just (d , s)
... | nothing = nothing

oper : Parser Op
oper = (plus <$ char '+') <|> (times <$ char '*')

expr : Nat → Parser Expr
expr zero    = fail
expr (suc n) = (lit <$> digit)
           <|> ((λ a o b → node o a b) <$ char '(' <*> expr n <*> oper <*> expr n <* char ')')

parse : Input → Maybe Expr
parse s with expr (length s) s
... | just (e , []) = just e
... | _             = nothing

------------------------------------------------------------------------
-- Round trip.

digit-print : ∀ d r → digit (digitChar d ∷ r) ≡ just (d , r)
digit-print d0 r = refl
digit-print d1 r = refl
digit-print d2 r = refl
digit-print d3 r = refl
digit-print d4 r = refl
digit-print d5 r = refl
digit-print d6 r = refl
digit-print d7 r = refl
digit-print d8 r = refl
digit-print d9 r = refl

oper-print : ∀ o r → oper (opChar o ∷ r) ≡ just (o , r)
oper-print plus  r = refl
oper-print times r = refl

data _≤_ : Nat → Nat → Set where
  z≤n : ∀ {n} → zero ≤ n
  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n

infix 4 _≤_

max : Nat → Nat → Nat
max zero    n       = n
max (suc m) zero    = suc m
max (suc m) (suc n) = suc (max m n)

depth : Expr → Nat
depth (lit _)      = zero
depth (node _ a b) = suc (max (depth a) (depth b))

≤-refl : ∀ {n} → n ≤ n
≤-refl {zero}  = z≤n
≤-refl {suc n} = s≤s ≤-refl

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans z≤n     q       = z≤n
≤-trans (s≤s p) (s≤s q) = s≤s (≤-trans p q)

≤-step : ∀ {m n} → m ≤ n → m ≤ suc n
≤-step z≤n     = z≤n
≤-step (s≤s p) = s≤s (≤-step p)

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

-- With more fuel than the depth, the parser reads a printed expression
-- and stops exactly where the printed text ends.
expr-print : ∀ e r {n} → suc (depth e) ≤ n → expr n (printS e r) ≡ just (e , r)
expr-print (lit d) r {suc n} p rewrite digit-print d r = refl
expr-print (node o a b) r {suc n} (s≤s p)
  rewrite expr-print a (opChar o ∷ printS b (')' ∷ r))
                     (≤-trans (s≤s (max-l (depth a) (depth b))) p)
        | oper-print o (printS b (')' ∷ r))
        | expr-print b (')' ∷ r) (≤-trans (s≤s (max-r (depth a) (depth b))) p) = refl

-- The input length is always enough fuel.
length-mono : ∀ e r → length r ≤ length (printS e r)
length-mono (lit d)      r = ≤-step ≤-refl
length-mono (node o a b) r =
  ≤-step (≤-trans (≤-step (≤-trans (≤-step (≤-refl {length r})) (length-mono b (')' ∷ r))))
                  (length-mono a (opChar o ∷ printS b (')' ∷ r))))

depth-length : ∀ e r → suc (depth e) ≤ length (printS e r)
depth-length (lit d)      r = s≤s z≤n
depth-length (node o a b) r =
  s≤s (max-lub (depth-length a X)
               (≤-trans (depth-length b (')' ∷ r)) (≤-trans (≤-step ≤-refl) (length-mono a X))))
  where X = opChar o ∷ printS b (')' ∷ r)

-- The parser inverts the printer on every expression.
parse-print : ∀ e → parse (print e) ≡ just e
parse-print e rewrite expr-print e [] (depth-length e []) = refl

------------------------------------------------------------------------
-- Computed examples.

chars : String → Input
chars = primStringToList

two-plus : Expr
two-plus = node times (node plus (lit d2) (lit d3)) (lit d4)

printed : print two-plus ≡ chars "((2+3)*4)"
printed = refl

parsed : parse (chars "((2+3)*4)") ≡ just two-plus
parsed = refl

-- Text with a missing parenthesis or trailing input is rejected.
unbalanced : parse (chars "((2+3)*4") ≡ nothing
unbalanced = refl

trailing : parse (chars "(2+3)4") ≡ nothing
trailing = refl

-- A precedence grammar with decimal numbers, built from the same
-- combinators and evaluated while it parses.
--
--   sum     ::= product ('+' product)*
--   product ::= atom ('*' atom)*
--   atom    ::= number | '(' sum ')'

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

number : Parser Nat
number = foldl (λ n d → n * 10 + digitValue d) 0 <$> many1 digit

sumP : Nat → Parser Nat
sumP zero    = fail
sumP (suc n) = chainl1 productP (_+_ <$ char '+')
  where
  atom    = number <|> (char '(' *> sumP n <* char ')')
  productP = chainl1 atom (_*_ <$ char '*')

calc : String → Maybe Nat
calc t with sumP (length (chars t)) (chars t)
... | just (v , []) = just v
... | _             = nothing

precedence : calc "2+3*4" ≡ just 14
precedence = refl

parentheses : calc "(2+3)*4" ≡ just 20
parentheses = refl

decimals : calc "12*10+7" ≡ just 127
decimals = refl
