{-# OPTIONS --safe --without-K #-}

module options where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)

------------------------------------------------------------------------
-- Option compatibility across imports

-- Agda orders a flag false before true. An infective flag that an imported
-- module uses must be used by its importer; a coinfective flag that the
-- importer uses must be used by the imported module.

data _≤_ : Bool → Bool → Set where
  off : ∀ {b} → false ≤ b
  on : true ≤ true

≤-trans : ∀ {a b c} → a ≤ b → b ≤ c → a ≤ c
≤-trans off q = off
≤-trans on on = on

data Kind : Set where
  infective coinfective : Kind

-- Whether a flag permits an import, from the flag in the importing module
-- and in the imported module.
Compatible : Kind → (current imported : Bool) → Set
Compatible infective current imported = imported ≤ current
Compatible coinfective current imported = current ≤ imported

-- The check is local: an import is checked against the module that names
-- it. Compatibility then holds along every chain of imports, so a --safe
-- module cannot reach an unsafe module through a safe one.
chain : ∀ k {a b c} → Compatible k a b → Compatible k b c → Compatible k a c
chain infective p q = ≤-trans q p
chain coinfective p q = ≤-trans p q

safe-chain :
  ∀ {middle bottom} →
  Compatible coinfective true middle →
  Compatible coinfective middle bottom →
  bottom ≡ true
safe-chain on on = refl

-- Agda relaxes --cubical-compatible for modules that keep K and are not
-- --safe: they may import modules that also keep K.
not : Bool → Bool
not true = false
not false = true

_∨_ : Bool → Bool → Bool
true ∨ b = true
false ∨ b = b

cubical-compatible-ok :
  (cubical current-k imported-k safe imported-cubical : Bool) → Bool
cubical-compatible-ok false current-k imported-k safe imported-cubical = true
cubical-compatible-ok true current-k imported-k safe imported-cubical =
  imported-cubical ∨ not (current-k ∨ (imported-k ∨ safe))

-- Under --safe the relaxation is gone: the rule is plain coinfectiveness.
cubical-compatible-safe :
  ∀ current-k imported-k imported-cubical →
  cubical-compatible-ok true current-k imported-k true imported-cubical
    ≡ imported-cubical
cubical-compatible-safe current-k imported-k true = refl
cubical-compatible-safe true imported-k false = refl
cubical-compatible-safe false true false = refl
cubical-compatible-safe false false false = refl

------------------------------------------------------------------------
-- Unsafe settings are refused after every pragma

-- A module's pragmas are applied one at a time, and --safe is checked on the
-- options after each one. A later pragma cannot undo an earlier refusal.

data Outcome : Set where
  accepted refused : Outcome

record Settings : Set where
  constructor settings
  field
    safe unsafe : Bool

check : Settings → Outcome
check (settings true true) = refused
check _ = accepted

apply-all : Settings → List (Settings → Settings) → Outcome
apply-all s [] = check s
apply-all s (p ∷ ps) with check (p s)
... | refused = refused
... | accepted = apply-all (p s) ps

refusal-is-final :
  ∀ s p ps → check (p s) ≡ refused → apply-all s (p ∷ ps) ≡ refused
refusal-is-final s p ps eq rewrite eq = refl

------------------------------------------------------------------------
-- Library flags come before the module's OPTIONS

-- The `flags:` field of the library file that owns a module is applied as
-- one more pragma, before the module's own OPTIONS pragmas. Options are
-- numbered, and a pragma is the list of values it writes, in order.

open import Agda.Builtin.Nat using (zero; suc; _==_) renaming (Nat to ℕ)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

Options : Set
Options = ℕ → Bool

data Write : Set where
  set : ℕ → Bool → Write

Pragma : Set
Pragma = List Write

if_then_else_ : {A : Set} → Bool → A → A → A
if true then x else y = x
if false then x else y = y

write : Write → Options → Options
write (set k b) o j = if k == j then b else o j

apply : Pragma → Options → Options
apply [] o = o
apply (w ∷ ws) o = apply ws (write w o)

_++_ : {A : Set} → List A → List A → List A
[] ++ ys = ys
(x ∷ xs) ++ ys = x ∷ (xs ++ ys)

concat : List Pragma → Pragma
concat [] = []
concat (p ∷ ps) = p ++ concat ps

-- The module's options: its library's flags, then its pragmas in order.
module-options : (flags : Pragma) → List Pragma → Options → Options
module-options flags pragmas = apply (flags ++ concat pragmas)

-- The last value a pragma writes to an option, if it writes one.
last : ℕ → Pragma → Maybe Bool
last j [] = nothing
last j (set k b ∷ ws) with last j ws | k == j
... | just c | _ = just c
... | nothing | true = just b
... | nothing | false = nothing

-- An option holds the last value written to it, or its previous value.
from : Maybe Bool → Bool → Bool
from (just b) _ = b
from nothing b = b

apply-last : ∀ ws o j → apply ws o j ≡ from (last j ws) (o j)
apply-last [] o j = refl
apply-last (set k b ∷ ws) o j
  rewrite apply-last ws (write (set k b) o) j
  with last j ws | k == j
... | just c | _ = refl
... | nothing | true = refl
... | nothing | false = refl

apply-++ : ∀ xs ys o → apply (xs ++ ys) o ≡ apply ys (apply xs o)
apply-++ [] ys o = refl
apply-++ (x ∷ xs) ys o = apply-++ xs ys (write x o)

-- A pragma decides every option it writes: what the library's flags said
-- about it no longer matters.
pragma-wins : ∀ flags pragmas o j {b} → last j (concat pragmas) ≡ just b →
  module-options flags pragmas o j ≡ b
pragma-wins flags pragmas o j eq
  rewrite apply-++ flags (concat pragmas) o
        | apply-last (concat pragmas) (apply flags o) j
        | eq = refl

-- An option the pragmas leave alone keeps the value the flags gave it.
flag-stands : ∀ flags pragmas o j → last j (concat pragmas) ≡ nothing →
  module-options flags pragmas o j ≡ apply flags o j
flag-stands flags pragmas o j eq
  rewrite apply-++ flags (concat pragmas) o
        | apply-last (concat pragmas) (apply flags o) j
        | eq = refl

-- Agda refuses an unsafe setting under --safe after each pragma, the flags
-- included. A module's pragmas cannot take back a refusal of its library's
-- flags.
run : (Options → Outcome) → Options → List Pragma → Outcome
run check o [] = check o
run check o (p ∷ ps) with check (apply p o)
... | refused = refused
... | accepted = run check (apply p o) ps

flags-refusal-final :
  ∀ check o flags pragmas → check (apply flags o) ≡ refused →
  run check o (flags ∷ pragmas) ≡ refused
flags-refusal-final check o flags pragmas eq rewrite eq = refl

-- --safe has no negative form: no pragma writes false to it. Once a
-- library's flags set it, every module the library owns uses it.
data Never-unset (j : ℕ) : Pragma → Set where
  done : Never-unset j []
  other : ∀ {k b ws} → (k == j) ≡ false → Never-unset j ws →
    Never-unset j (set k b ∷ ws)
  sets : ∀ {k ws} → Never-unset j ws → Never-unset j (set k true ∷ ws)

kept : ∀ j ws o → Never-unset j ws → o j ≡ true → apply ws o j ≡ true
kept j [] o done holds = holds
kept j (set k b ∷ ws) o (other ne rest) holds =
  kept j ws (write (set k b) o) rest (step ne)
  where
  step : (k == j) ≡ false → write (set k b) o j ≡ true
  step ne rewrite ne = holds
kept j (set k true ∷ ws) o (sets rest) holds =
  kept j ws (write (set k true) o) rest step
  where
  step : write (set k true) o j ≡ true
  step with k == j
  ... | true = refl
  ... | false = holds

library-sets : ∀ j flags pragmas o →
  apply flags o j ≡ true → Never-unset j (concat pragmas) →
  module-options flags pragmas o j ≡ true
library-sets j flags pragmas o holds never
  rewrite apply-++ flags (concat pragmas) o =
  kept j (concat pragmas) (apply flags o) never holds

------------------------------------------------------------------------
-- Imports across library boundaries

-- An import is checked against the options of the two modules, each from its
-- own library's flags and its own pragmas. Nothing else about the libraries
-- enters the check, so the compatibility of a chain of imports holds
-- whatever libraries the chain passes through.

record Module : Set where
  constructor module-with
  field
    flags : Pragma          -- of the library file that owns the module
    pragmas : List Pragma  -- the module's OPTIONS pragmas

options-of : Options → Module → Options
options-of defaults (module-with flags pragmas) =
  module-options flags pragmas defaults

-- A chain of accepted imports from `top` down to `bottom` for option `j`.
data Imports (k : Kind) (j : ℕ) (defaults : Options) : Module → Module → Set where
  itself : ∀ {m} → Imports k j defaults m m
  imports : ∀ {top middle bottom} →
    Compatible k (options-of defaults top j) (options-of defaults middle j) →
    Imports k j defaults middle bottom →
    Imports k j defaults top bottom

reflexive : ∀ k b → Compatible k b b
reflexive infective false = off
reflexive infective true = on
reflexive coinfective false = off
reflexive coinfective true = on

across : ∀ {k j defaults top bottom} → Imports k j defaults top bottom →
  Compatible k (options-of defaults top j) (options-of defaults bottom j)
across {k} {j} {defaults} {top} itself =
  reflexive k (options-of defaults top j)
across {k} (imports step rest) = chain k step (across rest)

-- A module whose library sets --safe reaches through accepted imports only
-- modules that use --safe, whether their own library sets it or their own
-- pragma does.
safe-library-reaches-safe :
  ∀ {j defaults top bottom} →
  options-of defaults top j ≡ true →
  Imports coinfective j defaults top bottom →
  options-of defaults bottom j ≡ true
safe-library-reaches-safe {j} {defaults} {top} {bottom} holds path =
  forced (options-of defaults top j) (options-of defaults bottom j) holds
    (across path)
  where
  forced : ∀ a b → a ≡ true → Compatible coinfective a b → b ≡ true
  forced true true refl on = refl

-- An infective flag that a library sets for its modules must be used by
-- every module that reaches them through imports, from whatever library.
infective-library-reaches-importers :
  ∀ {j defaults top bottom} →
  options-of defaults bottom j ≡ true →
  Imports infective j defaults top bottom →
  options-of defaults top j ≡ true
infective-library-reaches-importers {j} {defaults} {top} {bottom} holds path =
  forced (options-of defaults top j) (options-of defaults bottom j) holds
    (across path)
  where
  forced : ∀ a b → b ≡ true → Compatible infective a b → a ≡ true
  forced true true refl on = refl
