module process_operations where

open import Agda.Builtin.Nat using (Nat; zero; suc; _+_; _*_; _==_)
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)
open import Agda.Builtin.Sigma using (Σ; _,_; fst; snd)
open import Agda.Builtin.Equality using (_≡_; refl)

-- Process operations as an effect signature with a pure handler.
--
-- The playground's Agda is pure and starts no processes. A program image is
-- a pure function from its standard input to its standard output and exit
-- code. A parent program is a tree of process commands: spawn, wait and
-- kill. The handler interprets them over an explicit process table. A
-- spawned process runs to completion when its parent waits for it; there is
-- no preemption or interleaving in this model. Proved for every table:
--
-- * waiting for a spawned process returns its exit code and output;
-- * a process can be waited for once: waiting reaps it;
-- * killing a process before waiting makes the wait report the signal;
-- * two spawns return distinct process identifiers;
-- * a shell pipeline p | q writes q of p's output and exits with q's code;
-- * running jobs one after another returns each job's result in order and
--   leaves the process table as it was;
-- * the handler respects bind.

infixr 4 _×_
infixl 1 _>>=_ _>>_
infix  0 if_then_else_

_×_ : Set → Set → Set
A × B = Σ A (λ _ → B)

if_then_else_ : ∀ {A : Set} → Bool → A → A → A
if true  then t else e = t
if false then t else e = e

==-refl : ∀ n → (n == n) ≡ true
==-refl zero    = refl
==-refl (suc n) = ==-refl n

data ⊥ : Set where

_≢_ : {A : Set} → A → A → Set
x ≢ y = x ≡ y → ⊥

cong : ∀ {A B : Set} (f : A → B) {x y : A} → x ≡ y → f x ≡ f y
cong f refl = refl

map : ∀ {A B : Set} → (A → B) → List A → List B
map f []       = []
map f (x ∷ xs) = f x ∷ map f xs

------------------------------------------------------------------------
-- Tables keyed by process identifiers; the first entry for a key wins.

Table : Set → Set
Table V = List (Nat × V)

lookup : ∀ {V : Set} → Nat → Table V → Maybe V
lookup k []              = nothing
lookup k ((k' , v) ∷ xs) = if k == k' then just v else lookup k xs

remove : ∀ {V : Set} → Nat → Table V → Table V
remove k []              = []
remove k ((k' , v) ∷ xs) = if k == k' then xs else (k' , v) ∷ remove k xs

------------------------------------------------------------------------
-- Program images and processes.

Bytes : Set
Bytes = List Nat

-- What a program does with its input: the bytes it writes and its exit code.
record Image : Set where
  constructor image
  field
    exec : Bytes → Bytes × Nat

open Image using (exec)

data Status : Set where
  exited   : Nat → Status
  signaled : Status

-- What a parent learns when a child is reaped.
record Exit : Set where
  constructor exit
  field
    status : Status
    stdout : Bytes

open Exit using (status; stdout)

-- A table entry: a process ready to run with its input, or one that was
-- killed and is waiting to be reaped.
data Proc : Set where
  ready  : Image → Bytes → Proc
  killed : Proc

data Cmd : Set where
  spawn : Image → Bytes → Cmd
  wait  : Nat → Cmd
  kill  : Nat → Cmd

Ret : Cmd → Set
Ret (spawn _ _) = Nat
Ret (wait _)    = Maybe Exit
Ret (kill _)    = Bool

data Sys (A : Set) : Set where
  pure : A → Sys A
  step : (c : Cmd) → (Ret c → Sys A) → Sys A

_>>=_ : ∀ {A B} → Sys A → (A → Sys B) → Sys B
pure a   >>= f = f a
step c k >>= f = step c (λ r → k r >>= f)

_>>_ : ∀ {A B} → Sys A → Sys B → Sys B
m >> n = m >>= λ _ → n

cmd : (c : Cmd) → Sys (Ret c)
cmd c = step c pure

record World : Set where
  constructor world
  field
    procs : Table Proc
    next  : Nat

open World using (procs; next)

-- Running a ready process to completion.
finish : Proc → Exit
finish (ready i inp) = exit (exited (snd (exec i inp))) (fst (exec i inp))
finish killed        = exit signaled []

reap : World → Nat → Maybe Proc → Maybe Exit × World
reap w pid nothing = nothing , w
reap (world ps n) pid (just p) = just (finish p) , world (remove pid ps) n

signal : World → Nat → Maybe Proc → Bool × World
signal w pid nothing = false , w
signal (world ps n) pid (just _) = true , world ((pid , killed) ∷ remove pid ps) n

perform : (c : Cmd) → World → Ret c × World
perform (spawn i inp) (world ps n) = n , world ((n , ready i inp) ∷ ps) (suc n)
perform (wait pid)    w = reap w pid (lookup pid (procs w))
perform (kill pid)    w = signal w pid (lookup pid (procs w))

run : ∀ {A} → Sys A → World → A × World
run (pure a)   w = a , w
run (step c k) w = run (k (fst (perform c w))) (snd (perform c w))

run-bind : ∀ {A B} (m : Sys A) (f : A → Sys B) w →
           run (m >>= f) w ≡ run (f (fst (run m w))) (snd (run m w))
run-bind (pure a)   f w = refl
run-bind (step c k) f w = run-bind (k (fst (perform c w))) f (snd (perform c w))

------------------------------------------------------------------------
-- Spawn and wait.

spawnWait : Image → Bytes → Sys (Maybe Exit)
spawnWait i inp = cmd (spawn i inp) >>= λ pid → cmd (wait pid)

-- Waiting for a spawned child returns what its image computes, and the
-- process table is left as it was.
spawn-wait : ∀ i inp w →
  run (spawnWait i inp) w
  ≡ (just (exit (exited (snd (exec i inp))) (fst (exec i inp))) , world (procs w) (suc (next w)))
spawn-wait i inp (world ps n) rewrite ==-refl n | ==-refl n = refl

-- A child is reaped by the first wait; a second wait finds nothing, as long
-- as the fresh identifier was not already in the table.
wait-twice : ∀ i inp w → lookup (next w) (procs w) ≡ nothing →
  fst (run (cmd (spawn i inp) >>= λ pid → cmd (wait pid) >> cmd (wait pid)) w) ≡ nothing
wait-twice i inp (world ps n) fresh rewrite ==-refl n | ==-refl n | fresh = refl

-- Killing a child before waiting makes the wait report the signal.
kill-wait : ∀ i inp w →
  fst (run (cmd (spawn i inp) >>= λ pid → cmd (kill pid) >> cmd (wait pid)) w)
  ≡ just (exit signaled [])
kill-wait i inp (world ps n) rewrite ==-refl n | ==-refl n = refl

-- Two spawns return distinct identifiers.
n≢suc : ∀ n → n ≢ suc n
n≢suc zero    ()
n≢suc (suc n) p = n≢suc n (cong pred p)
  where
    pred : Nat → Nat
    pred zero    = zero
    pred (suc m) = m

fresh-pids : ∀ i j x y w →
  let pids = fst (run (cmd (spawn i x) >>= λ p → cmd (spawn j y) >>= λ q → pure (p , q)) w)
  in fst pids ≢ snd pids
fresh-pids i j x y (world ps n) = n≢suc n

------------------------------------------------------------------------
-- A shell pipeline p | q: run p on the input, feed its output to q. The
-- pipeline's exit status is q's, as in a POSIX shell.

feed : Image → Maybe Exit → Sys (Maybe Exit)
feed q nothing  = pure nothing
feed q (just e) = spawnWait q (stdout e)

pipe : Image → Image → Bytes → Sys (Maybe Exit)
pipe p q inp = spawnWait p inp >>= feed q

pipe-composes : ∀ p q inp w →
  fst (run (pipe p q inp) w)
  ≡ just (exit (exited (snd (exec q (fst (exec p inp))))) (fst (exec q (fst (exec p inp)))))
pipe-composes p q inp (world ps n) rewrite ==-refl n | ==-refl n = refl

------------------------------------------------------------------------
-- Jobs run one after another. Each result is the job's exit, and the table
-- is unchanged at the end; only the counter of identifiers moves on.

Job : Set
Job = Image × Bytes

result : Job → Exit
result (i , inp) = finish (ready i inp)

collect : Maybe Exit → Sys (List (Maybe Exit)) → Sys (List (Maybe Exit))
collect e rest = rest >>= λ es → pure (e ∷ es)

runAll : List Job → Sys (List (Maybe Exit))
runAll []              = pure []
runAll ((i , inp) ∷ js) = spawnWait i inp >>= λ e → collect e (runAll js)

length : ∀ {A : Set} → List A → Nat
length []       = 0
length (_ ∷ xs) = suc (length xs)

+-suc : ∀ m n → m + suc n ≡ suc (m + n)
+-suc zero    n = refl
+-suc (suc m) n = cong suc (+-suc m n)

runAll-results : ∀ js ps n →
  run (runAll js) (world ps n) ≡ (map (λ j → just (result j)) js , world ps (length js + n))
runAll-results [] ps n = refl
runAll-results ((i , inp) ∷ js) ps n
  rewrite ==-refl n | ==-refl n
        | run-bind (runAll js) (λ es → pure (just (result (i , inp)) ∷ es)) (world ps (suc n))
        | runAll-results js ps (suc n)
        | +-suc (length js) n = refl

------------------------------------------------------------------------
-- Computed samples: `double` doubles each byte and exits 0; `sum` writes
-- the sum of its input and exits 1 when the sum is zero.

double : Image
double = image (λ bs → map (λ b → b * 2) bs , 0)

total : Bytes → Nat
total []       = 0
total (b ∷ bs) = b + total bs

sum : Image
sum = image (λ bs → total bs ∷ [] , code (total bs))
  where
    code : Nat → Nat
    code zero    = 1
    code (suc _) = 0

piped : fst (run (pipe double sum (1 ∷ 2 ∷ 3 ∷ [])) (world [] 100))
        ≡ just (exit (exited 0) (12 ∷ []))
piped = refl

empty-input : fst (run (pipe double sum []) (world [] 0)) ≡ just (exit (exited 1) (0 ∷ []))
empty-input = refl
