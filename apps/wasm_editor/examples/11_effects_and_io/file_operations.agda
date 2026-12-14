module file_operations where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- File operations as an effect signature with a pure handler.
--
-- Agda in the playground is pure: nothing here touches a real disk. A
-- program is a value of a free monad over a signature of file commands, and
-- a handler interprets it over an explicit world: a file system, a table of
-- open descriptors, and the next descriptor number. The laws below are
-- proved for every world and every path, not only computed for a sample:
--
-- * the handler respects bind, so a program can be run in pieces;
-- * after writing a file, reading it back returns exactly the bytes written;
-- * two writes through one descriptor append in order;
-- * writing one file leaves every other file unchanged;
-- * opening and closing a file leaves the descriptor table as it was;
-- * a closed descriptor can be neither read nor written.

infixr 4 _×_
infixr 5 _++_
infixl 1 _>>=_ _>>_
infix  0 if_then_else_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

_++_ : ∀ {A : Set} → List A → List A → List A
[]       ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then t else e = t
if false then t else e = e

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

------------------------------------------------------------------------
-- A generic free monad over a signature of operations.

-- A signature lists the operations and the type each one returns.
record Sig : Set₁ where
  field
    Op  : Set
    Ret : Op → Set

open Sig using (Op; Ret)

-- A program either returns, or performs one operation and continues with
-- its result.
data Free (S : Sig) (A : Set) : Set where
  pure : A → Free S A
  step : (o : Op S) → (Ret S o → Free S A) → Free S A

_>>=_ : ∀ {S A B} → Free S A → (A → Free S B) → Free S B
pure a   >>= f = f a
step o k >>= f = step o (λ r → k r >>= f)

_>>_ : ∀ {S A B} → Free S A → Free S B → Free S B
m >> n = m >>= λ _ → n

-- The monad laws hold for what a handler observes; see `run-bind`,
-- `run-right-identity` and `run-assoc` below.

------------------------------------------------------------------------
-- The commands, and the world they act on.

Path Fd : Set
Path = Nat
Fd   = Nat

Bytes : Set
Bytes = List Nat

-- An open descriptor remembers its file, its read position, and whether it
-- was opened for writing.
record Desc : Set where
  constructor desc
  field
    path     : Path
    pos      : Nat
    writable : Bool

data Cmd : Set where
  openRead  : Path → Cmd            -- fails if the file does not exist
  openWrite : Path → Cmd            -- creates or truncates the file
  read      : Fd → Cmd              -- reads the rest of the file
  write     : Fd → Bytes → Cmd      -- appends to the file
  close     : Fd → Cmd

CmdRet : Cmd → Set
CmdRet (openRead _)  = Maybe Fd
CmdRet (openWrite _) = Fd
CmdRet (read _)      = Maybe Bytes
CmdRet (write _ _)   = Bool
CmdRet (close _)     = Bool

FileSig : Sig
FileSig = record { Op = Cmd ; Ret = CmdRet }

FileIO : Set → Set
FileIO = Free FileSig

-- A table maps keys to values; the first entry for a key wins.
Table : Set → Set
Table V = List (Nat × V)

lookup : ∀ {V : Set} → Nat → Table V → Maybe V
lookup k []              = nothing
lookup k ((k' , v) ∷ xs) = if k == k' then just v else lookup k xs

remove : ∀ {V : Set} → Nat → Table V → Table V
remove k []              = []
remove k ((k' , v) ∷ xs) = if k == k' then xs else (k' , v) ∷ remove k xs

record World : Set where
  constructor world
  field
    files : Table Bytes
    fds   : Table Desc
    next  : Fd

open World using (files; fds; next)

contents : Path → Table Bytes → Bytes
contents p fs with lookup p fs
... | just bs = bs
... | nothing = []

drop : ∀ {A : Set} → Nat → List A → List A
drop zero    xs       = xs
drop (suc n) []       = []
drop (suc n) (x ∷ xs) = drop n xs

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

-- One command against the world. Each case that consults a table hands the
-- lookup to a helper, so the cases read as the specification.
opened : World → Path → Maybe Bytes → Maybe Fd × World
opened w p nothing  = nothing , w
opened (world fs ds n) p (just _) = just n , world fs ((n , desc p 0 false) ∷ ds) (suc n)

readFrom : World → Fd → Maybe Desc → Maybe Bytes × World
readFrom w fd nothing = nothing , w
readFrom (world fs ds n) fd (just (desc p i b)) =
  let bs = drop i (contents p fs) in
  just bs , world fs ((fd , desc p (i + length bs) b) ∷ remove fd ds) n

writeTo : World → Bytes → Maybe Desc → Bool × World
writeTo w bs nothing                    = false , w
writeTo w bs (just (desc p i false))    = false , w
writeTo (world fs ds n) bs (just (desc p i true)) =
  true , world ((p , contents p fs ++ bs) ∷ fs) ds n

closed : World → Fd → Maybe Desc → Bool × World
closed w fd nothing = false , w
closed (world fs ds n) fd (just _) = true , world fs (remove fd ds) n

perform : (c : Cmd) → World → CmdRet c × World
perform (openRead p) w  = opened w p (lookup p (files w))
perform (openWrite p) (world fs ds n) =
  n , world ((p , []) ∷ fs) ((n , desc p 0 true) ∷ ds) (suc n)
perform (read fd) w     = readFrom w fd (lookup fd (fds w))
perform (write fd bs) w = writeTo w bs (lookup fd (fds w))
perform (close fd) w    = closed w fd (lookup fd (fds w))

-- The handler: perform each command and feed its result to the rest.
run : ∀ {A} → FileIO A → World → A × World
run (pure a)   w = a , w
run (step c k) w = run (k (fst (perform c w))) (snd (perform c w))

------------------------------------------------------------------------
-- The handler respects bind: running m >>= f runs m, then f on its result
-- in the world m left behind.

run-bind : ∀ {A B} (m : FileIO A) (f : A → FileIO B) w →
           run (m >>= f) w ≡ run (f (fst (run m w))) (snd (run m w))
run-bind (pure a)   f w = refl
run-bind (step c k) f w = run-bind (k (fst (perform c w))) f (snd (perform c w))

-- Left identity, pure a >>= f = f a, holds by definition. Right identity
-- and associativity hold for every run, by induction on the program.
run-right-identity : ∀ {A} (m : FileIO A) w → run (m >>= pure) w ≡ run m w
run-right-identity (pure a)   w = refl
run-right-identity (step c k) w = run-right-identity (k (fst (perform c w))) (snd (perform c w))

run-assoc : ∀ {A B C} (m : FileIO A) (f : A → FileIO B) (g : B → FileIO C) w →
            run ((m >>= f) >>= g) w ≡ run (m >>= λ a → f a >>= g) w
run-assoc (pure a)   f g w = refl
run-assoc (step c k) f g w = run-assoc (k (fst (perform c w))) f g (snd (perform c w))

------------------------------------------------------------------------
-- Derived operations.

cmd : (c : Cmd) → FileIO (CmdRet c)
cmd c = step c pure

writeFile : Path → Bytes → FileIO Bool
writeFile p bs = cmd (openWrite p) >>= λ fd → cmd (write fd bs) >>= λ ok → cmd (close fd) >> pure ok

readWith : Maybe Fd → FileIO (Maybe Bytes)
readWith nothing   = pure nothing
readWith (just fd) = cmd (read fd) >>= λ bs → cmd (close fd) >> pure bs

readFile : Path → FileIO (Maybe Bytes)
readFile p = cmd (openRead p) >>= readWith

------------------------------------------------------------------------
-- The proofs below run the handler symbolically. Every table lookup of a
-- key just inserted compares the key with itself, and `==-refl` decides
-- that comparison; each rewrite exposes the next command's lookup.

-- Read after write: from any world, writing bs to p and then reading p
-- returns exactly bs.

read-after-write : ∀ p bs w →
  fst (run (writeFile p bs >> readFile p) w) ≡ just bs
read-after-write p bs (world fs ds n)
  rewrite ==-refl n | ==-refl p | ==-refl n | ==-refl p | ==-refl n | ==-refl p = refl

-- Writing succeeds.
write-succeeds : ∀ p bs w → fst (run (writeFile p bs) w) ≡ true
write-succeeds p bs (world fs ds n) rewrite ==-refl n = refl

------------------------------------------------------------------------
-- Two writes through one descriptor append in order.

append-twice : ∀ p xs ys w →
  contents p (files (snd (run (cmd (openWrite p) >>= λ fd →
                               cmd (write fd xs) >> cmd (write fd ys)) w)))
  ≡ xs ++ ys
append-twice p xs ys (world fs ds n) rewrite ==-refl n | ==-refl p | ==-refl n | ==-refl p = refl

------------------------------------------------------------------------
-- Writing one file leaves every other file unchanged.

write-frame : ∀ p q bs w → (q == p) ≡ false →
  contents q (files (snd (run (writeFile p bs) w))) ≡ contents q (files w)
write-frame p q bs (world fs ds n) ne rewrite ==-refl n | ==-refl n | ne = refl

------------------------------------------------------------------------
-- Opening and closing an existing file leaves the descriptor table as it
-- was. Only the counter of fresh descriptors moves on.

closeIfOpen : Maybe Fd → FileIO Bool
closeIfOpen nothing   = pure false
closeIfOpen (just fd) = cmd (close fd)

open-close : ∀ p w bs → lookup p (files w) ≡ just bs →
  fds (snd (run (cmd (openRead p) >>= closeIfOpen) w)) ≡ fds w
open-close p (world fs ds n) bs found rewrite found | ==-refl n | ==-refl n = refl

-- Opening a missing file fails and changes nothing.
open-missing : ∀ p w → lookup p (files w) ≡ nothing →
  run (cmd (openRead p)) w ≡ (nothing , w)
open-missing p w missing rewrite missing = refl

------------------------------------------------------------------------
-- A closed descriptor can be neither read nor written. In a world whose
-- next descriptor is fresh, a descriptor that was opened and closed again is
-- gone from the table.

closed-read : ∀ p w → lookup (next w) (fds w) ≡ nothing →
  fst (run (cmd (openWrite p) >>= λ fd → cmd (close fd) >> cmd (read fd)) w) ≡ nothing
closed-read p (world fs ds n) fresh rewrite ==-refl n | ==-refl n | fresh = refl

closed-write : ∀ p bs w → lookup (next w) (fds w) ≡ nothing →
  fst (run (cmd (openWrite p) >>= λ fd → cmd (close fd) >> cmd (write fd bs)) w) ≡ false
closed-write p bs (world fs ds n) fresh rewrite ==-refl n | ==-refl n | fresh = refl

------------------------------------------------------------------------
-- A sample run, computed: copy file 1 to file 2 in a small world.

copyTo : Path → Maybe Bytes → FileIO Bool
copyTo dst nothing   = pure false
copyTo dst (just bs) = writeFile dst bs

copy : Path → Path → FileIO Bool
copy src dst = readFile src >>= copyTo dst

disk : World
disk = world ((1 , 72 ∷ 105 ∷ []) ∷ []) [] 0

copied : contents 2 (files (snd (run (copy 1 2) disk))) ≡ 72 ∷ 105 ∷ []
copied = refl

missing-source : fst (run (copy 7 2) disk) ≡ false
missing-source = refl
