module stdio_operations where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Unit using (⊤; tt)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.String using (String; primStringAppend; primShowNat)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Standard input and output as an effect signature with a pure handler.
--
-- The playground's Agda is pure, so these programs do not read a terminal.
-- A program is a tree of `getLine` and `putLine` requests. The handler
-- answers them from an explicit input stream and collects the lines written,
-- in order. With that model the following are proved for every input:
--
-- * the handler respects bind: output of m >>= f is m's output then f's;
-- * `cat` copies its input to its output and consumes all of it;
-- * `interact f` writes f of every line, and `wc` counts the lines;
-- * a program only ever consumes a prefix of its input;
-- * the greeting dialogue answers any name.
--
-- Programs that loop until end of input take fuel, an upper bound on the
-- number of lines they handle; the theorems say how much is enough.

infixr 4 _×_
infixr 5 _++_
infixl 1 _>>=_ _>>_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

trans : ∀ {A : Set} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
trans refl q = q

++-assoc : ∀ {A : Set} (xs ys zs : List A) → (xs ++ ys) ++ zs ≡ xs ++ (ys ++ zs)
++-assoc []       ys zs = refl
++-assoc (x ∷ xs) ys zs = cong (x ∷_) (++-assoc xs ys zs)

------------------------------------------------------------------------
-- Programs.

-- Each request names the type of its answer: a line, or nothing at the end
-- of input, for `getLine`; no information for `putLine`.
data Request : Set where
  getLine : Request
  putLine : String → Request

Answer : Request → Set
Answer getLine     = Maybe String
Answer (putLine _) = ⊤

data IO (A : Set) : Set where
  pure : A → IO A
  ask  : (r : Request) → (Answer r → IO A) → IO A

_>>=_ : ∀ {A B} → IO A → (A → IO B) → IO B
pure a  >>= f = f a
ask r k >>= f = ask r (λ x → k x >>= f)

_>>_ : ∀ {A B} → IO A → IO B → IO B
m >> n = m >>= λ _ → n

get : IO (Maybe String)
get = ask getLine pure

put : String → IO ⊤
put s = ask (putLine s) (λ _ → pure tt)

------------------------------------------------------------------------
-- The handler. It returns the result, the input left unread, and the lines
-- written, first line first.

record Outcome (A : Set) : Set where
  constructor outcome
  field
    result : A
    rest   : List String
    output : List String

open Outcome using (result; rest; output)

-- Writing a line puts it in front of whatever the rest of the program writes.
emit : ∀ {A} → String → Outcome A → Outcome A
emit s (outcome a r o) = outcome a r (s ∷ o)

run : ∀ {A} → IO A → List String → Outcome A
run (pure a)            inp      = outcome a inp []
run (ask getLine k)     []       = run (k nothing) []
run (ask getLine k)     (l ∷ ls) = run (k (just l)) ls
run (ask (putLine s) k) inp      = emit s (run (k tt) inp)

------------------------------------------------------------------------
-- The handler respects bind: m >>= f reads what m reads and then what f
-- reads, and writes m's lines followed by f's.

after : ∀ {A B} → Outcome A → (A → IO B) → Outcome B
after (outcome a r o) f with run (f a) r
... | outcome b r' o' = outcome b r' (o ++ o')

emit-after : ∀ {A B} s (x : Outcome A) (f : A → IO B) → emit s (after x f) ≡ after (emit s x) f
emit-after s (outcome a r o) f with run (f a) r
... | outcome b r' o' = refl

run-bind : ∀ {A B} (m : IO A) (f : A → IO B) inp → run (m >>= f) inp ≡ after (run m inp) f
run-bind (pure a) f inp with run (f a) inp
... | outcome b r o = refl
run-bind (ask getLine k)     f []       = run-bind (k nothing) f []
run-bind (ask getLine k)     f (l ∷ ls) = run-bind (k (just l)) f ls
run-bind (ask (putLine s) k) f inp      =
  trans (cong (emit s) (run-bind (k tt) f inp)) (emit-after s (run (k tt) inp) f)

------------------------------------------------------------------------
-- A program consumes a prefix of its input: what is left is a suffix.

data Suffix {A : Set} : List A → List A → Set where
  here  : ∀ {xs} → Suffix xs xs
  there : ∀ {x ys xs} → Suffix ys xs → Suffix ys (x ∷ xs)

suffix-emit : ∀ {A} s (x : Outcome A) inp → Suffix (rest x) inp → Suffix (rest (emit s x)) inp
suffix-emit s (outcome a r o) inp p = p

consumes-prefix : ∀ {A} (m : IO A) inp → Suffix (rest (run m inp)) inp
consumes-prefix (pure a)            inp      = here
consumes-prefix (ask getLine k)     []       = consumes-prefix (k nothing) []
consumes-prefix (ask getLine k)     (l ∷ ls) = there (consumes-prefix (k (just l)) ls)
consumes-prefix (ask (putLine s) k) inp      =
  suffix-emit s (run (k tt) inp) inp (consumes-prefix (k tt) inp)

------------------------------------------------------------------------
-- cat: copy every line until the end of input.

cat : Nat → IO ⊤
catLine : Nat → Maybe String → IO ⊤

cat zero    = pure tt
cat (suc n) = get >>= catLine n

catLine n nothing  = pure tt
catLine n (just l) = put l >> cat n

-- With one more unit of fuel than there are lines, cat writes the input and
-- reads all of it. Any extra fuel is unused.
cat-copies : ∀ ls k → run (cat (length ls + suc k)) ls ≡ outcome tt [] ls
cat-copies []       k = refl
cat-copies (l ∷ ls) k = cong (emit l) (cat-copies ls k)

------------------------------------------------------------------------
-- interact: transform every line with a pure function.

interact : (String → String) → Nat → IO ⊤
interactLine : (String → String) → Nat → Maybe String → IO ⊤

interact f zero    = pure tt
interact f (suc n) = get >>= interactLine f n

interactLine f n nothing  = pure tt
interactLine f n (just l) = put (f l) >> interact f n

interact-maps : ∀ f ls k → run (interact f (length ls + suc k)) ls ≡ outcome tt [] (map f ls)
interact-maps f []       k = refl
interact-maps f (l ∷ ls) k = cong (emit (f l)) (interact-maps f ls k)

-- cat is interact with the identity, observed through the handler, for
-- every amount of fuel and every input.
cat-is-interact : ∀ n ls → run (cat n) ls ≡ run (interact (λ s → s) n) ls
cat-is-interact zero    ls       = refl
cat-is-interact (suc n) []       = refl
cat-is-interact (suc n) (l ∷ ls) = cong (emit l) (cat-is-interact n ls)

------------------------------------------------------------------------
-- wc: count the lines, then print the count.

count : Nat → Nat → IO Nat
countLine : Nat → Nat → Maybe String → IO Nat

count acc zero    = pure acc
count acc (suc n) = get >>= countLine acc n

countLine acc n nothing  = pure acc
countLine acc n (just _) = count (suc acc) n

wc : Nat → IO ⊤
wc fuel = count 0 fuel >>= λ n → put (primShowNat n)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

count-lines : ∀ acc ls k → run (count acc (length ls + suc k)) ls ≡ outcome (length ls + acc) [] []
count-lines acc []       k = refl
count-lines acc (l ∷ ls) k =
  trans (count-lines (suc acc) ls k) (cong (λ n → outcome n [] []) (+-suc (length ls) acc))

-- Through run-bind, the count becomes the single line wc writes.
wc-prints : ∀ ls k → output (run (wc (length ls + suc k)) ls) ≡ primShowNat (length ls + 0) ∷ []
wc-prints ls k rewrite run-bind (count 0 (length ls + suc k)) (λ n → put (primShowNat n)) ls
                     | count-lines 0 ls k = refl

------------------------------------------------------------------------
-- A dialogue: ask for a name and greet whoever answers.

greet : IO ⊤
greetLine : Maybe String → IO ⊤

greet = put "What is your name?" >> get >>= greetLine

greetLine nothing  = put "Goodbye."
greetLine (just n) = put (primStringAppend "Hello, " n)

greets : ∀ name ls →
  run greet (name ∷ ls) ≡ outcome tt ls ("What is your name?" ∷ primStringAppend "Hello, " name ∷ [])
greets name ls = refl

greets-nobody : run greet [] ≡ outcome tt [] ("What is your name?" ∷ "Goodbye." ∷ [])
greets-nobody = refl

------------------------------------------------------------------------
-- Computed samples.

shout : String → String
shout s = primStringAppend s "!"

sample : output (run (interact shout 10) ("a" ∷ "b" ∷ [])) ≡ "a!" ∷ "b!" ∷ []
sample = refl

counted : output (run (wc 10) ("x" ∷ "y" ∷ "z" ∷ [])) ≡ "3" ∷ []
counted = refl
