{-# OPTIONS --safe --without-K #-}

module warning_triggers where

open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Maybe using (Maybe; just; nothing)

------------------------------------------------------------------------
-- Refusing what agx does not decide

-- A warning is decided, or Agda raises it only around syntax that the
-- source may contain. The refusal is the first warning that is fatal,
-- undecided, and possible in the source.

module _ (Name : Set) (fatal decided possible : Name → Bool) where

  _∧_ : Bool → Bool → Bool
  true ∧ b = b
  false ∧ _ = false

  not : Bool → Bool
  not true = false
  not false = true

  refused : Name → Bool
  refused w = fatal w ∧ (not (decided w) ∧ possible w)

  pick : Bool → Name → Maybe Name → Maybe Name
  pick true w _ = just w
  pick false _ later = later

  refusal : List Name → Maybe Name
  refusal [] = nothing
  refusal (w ∷ ws) = pick (refused w) w (refusal ws)

  data All (P : Name → Set) : List Name → Set where
    [] : All P []
    _∷_ : ∀ {w ws} → P w → All P ws → All P (w ∷ ws)

  -- A module that is not refused cannot meet a fatal warning that agx does
  -- not decide: every such warning is impossible in its source.
  sound : ∀ ws → refusal ws ≡ nothing → All (λ w → refused w ≡ false) ws
  sound [] _ = []
  sound (w ∷ ws) p = step (refused w) refl p
    where
    step : ∀ b → refused w ≡ b → pick b w (refusal ws) ≡ nothing →
           All (λ v → refused v ≡ false) (w ∷ ws)
    step true _ ()
    step false q p = q ∷ sound ws p

------------------------------------------------------------------------
-- Verdicts: refusing never makes a verdict wrong

-- A check passes the sites where Agda may raise a warning: a clause's
-- variables, a keyword, a pragma. At each site Agda raises the warning or
-- not, and agx forms its own answer. The site's mode says how agx's answer
-- relates to Agda's, and what agx does with it:
--
--   exact   agx's answer is Agda's, and agx warns (Session.warn). A fatal
--           warning stops the check. Any other is kept, and a kept error
--           warning rejects the module at the end.
--   over    agx sees the warning wherever Agda raises it, perhaps also
--           elsewhere, and leaves it undecided (Session.undecided): a fatal
--           warning refuses the module, any other is ignored. A clause that
--           another clause's split reached, the variables after an absurd
--           pattern, and the trigger syntax of Warning_triggers are such
--           sites.
--   strict  agx's answer is Agda's, and agx rejects where Agda only warns,
--           as for a directive that names what a module does not export.
--
-- Agda rejects a module when it raises a warning that is fatal, or that is
-- an error warning. The model covers only verdicts that warnings cause; the
-- module is otherwise assumed to check alike in both.

module verdicts (Name : Set) (fatal error : Name → Bool) where

  data Mode : Set where
    exact over strict : Mode

  record Site : Set where
    constructor site
    field
      warning : Name
      mode : Mode
      agda : Bool
      seen : Bool

  open Site using (warning; mode; agda; seen)

  data Agda : Set where
    accepts rejects : Agda

  data Verdict : Set where
    accept reject refuse : Verdict

  or : Bool → Bool → Bool
  or true _ = true
  or false b = b

  raise : Bool → Bool → Agda → Agda
  raise true true _ = rejects
  raise _ _ rest = rest

  -- Agda's verdict: the first raised warning that is fatal or an error.
  agda-verdict : List Site → Agda
  agda-verdict [] = accepts
  agda-verdict (s ∷ ss) =
    raise (agda s) (or (fatal (warning s)) (error (warning s)))
      (agda-verdict ss)

  -- agx's verdict, which records whether an error warning has been kept.
  finish : Bool → Verdict
  finish false = accept
  finish true = reject

  mutual
    run : Bool → List Site → Verdict
    run kept [] = finish kept
    run kept (site w m a v ∷ ss) = act kept w m v (fatal w) ss

    act : Bool → Name → Mode → Bool → Bool → List Site → Verdict
    act kept w m false _ ss = run kept ss
    act kept w exact true true ss = reject
    act kept w exact true false ss = run (or kept (error w)) ss
    act kept w over true true ss = refuse
    act kept w over true false ss = run kept ss
    act kept w strict true _ ss = reject

  -- What agx's answer must satisfy at each site. An undecided warning must
  -- also be benign, since refusing covers only the fatal ones.
  data Faithful : Site → Set where
    exact : ∀ {w a} → Faithful (site w exact a a)
    strict : ∀ {w a} → Faithful (site w strict a a)
    over : ∀ {w a v} → (a ≡ true → v ≡ true) → error w ≡ false →
           Faithful (site w over a v)

  data Every (P : Site → Set) : List Site → Set where
    [] : Every P []
    _∷_ : ∀ {s ss} → P s → Every P ss → Every P (s ∷ ss)

  data Some (P : Site → Set) : List Site → Set where
    here : ∀ {s ss} → P s → Some P (s ∷ ss)
    there : ∀ {s ss} → Some P ss → Some P (s ∷ ss)

  data _⊎_ (A B : Set) : Set where
    inj₁ : A → A ⊎ B
    inj₂ : B → A ⊎ B

  data ⊥ : Set where

  -- Where agx is stricter than Agda: a strict site raised with a warning that
  -- is neither fatal nor an error.
  record Stricter (s : Site) : Set where
    constructor stricter
    field
      is-strict : mode s ≡ strict
      raised : agda s ≡ true
      benign : or (fatal (warning s)) (error (warning s)) ≡ false

  -- Where agx refuses: an undecided warning that agx sees and that is fatal.
  record Refused (s : Site) : Set where
    constructor refused-at
    field
      is-over : mode s ≡ over
      sighted : seen s ≡ true
      is-fatal : fatal (warning s) ≡ true

  private
    true≢false : true ≡ false → ⊥
    true≢false ()

    or-true : ∀ a b → or a b ≡ true → (a ≡ true) ⊎ (b ≡ true)
    or-true true _ _ = inj₁ refl
    or-true false b p = inj₂ p

    or-false : ∀ a → or a false ≡ a
    or-false true = refl
    or-false false = refl

  -- Once an error warning is kept, agx never accepts.
  mutual
    kept-rejects : ∀ ss → run true ss ≡ accept → ⊥
    kept-rejects [] ()
    kept-rejects (site w m a v ∷ ss) p = kept-act w m v (fatal w) ss p

    kept-act : ∀ w m v b ss → act true w m v b ss ≡ accept → ⊥
    kept-act w m false b ss p = kept-rejects ss p
    kept-act w exact true true ss ()
    kept-act w exact true false ss p = kept-rejects ss p
    kept-act w over true true ss ()
    kept-act w over true false ss p = kept-rejects ss p
    kept-act w strict true b ss ()

  -- An accepted module raises, in Agda, no warning that rejects it.
  mutual
    accept-sound : ∀ ss → Every Faithful ss → run false ss ≡ accept →
                   agda-verdict ss ≡ accepts
    accept-sound [] _ _ = refl
    accept-sound (site w m a v ∷ ss) (f ∷ fs) p =
      accept-act w m a v (fatal w) refl ss f fs p

    accept-act : ∀ w m a v b → fatal w ≡ b → ∀ ss →
                 Faithful (site w m a v) → Every Faithful ss →
                 act false w m v b ss ≡ accept →
                 raise a (or (fatal w) (error w)) (agda-verdict ss) ≡ accepts
    -- agx does not see the warning, so Agda does not raise it.
    accept-act w exact false false b _ ss exact fs p = accept-sound ss fs p
    accept-act w strict false false b _ ss strict fs p = accept-sound ss fs p
    accept-act w over false false b _ ss (over _ _) fs p = accept-sound ss fs p
    accept-act w over true false b _ ss (over sees _) fs p with sees refl
    ... | ()
    -- agx sees a benign exact warning and keeps it.
    accept-act w exact true true false q ss exact fs p with error w in e
    ... | true = absurd (kept-rejects ss p)
    ... | false rewrite q = accept-sound ss fs p
    -- agx sees an undecided warning that is not fatal and ignores it.
    accept-act w over a true false q ss (over _ e) fs p rewrite q | e =
      raise-benign a (accept-sound ss fs p)
    -- Anything else stops agx without accepting.
    accept-act w exact true true true _ ss _ _ ()
    accept-act w over a true true _ ss _ _ ()
    accept-act w strict a true b _ ss _ _ ()

    absurd : {A : Set} → ⊥ → A
    absurd ()

    raise-benign : ∀ a {rest} → rest ≡ accepts → raise a false rest ≡ accepts
    raise-benign true p = p
    raise-benign false p = p

  -- A rejected module is rejected by Agda too, unless agx passed a strict
  -- site where Agda only warns.
  mutual
    reject-sound : ∀ kept ss → Every Faithful ss → run kept ss ≡ reject →
                   (kept ≡ true) ⊎ ((agda-verdict ss ≡ rejects) ⊎ Some Stricter ss)
    reject-sound false [] _ ()
    reject-sound true [] _ _ = inj₁ refl
    reject-sound kept (site w m a v ∷ ss) (f ∷ fs) p =
      reject-act kept w m a v (fatal w) refl ss f fs p

    reject-act : ∀ kept w m a v b → fatal w ≡ b → ∀ ss →
                 Faithful (site w m a v) → Every Faithful ss →
                 act kept w m v b ss ≡ reject →
                 (kept ≡ true) ⊎
                 ((raise a (or (fatal w) (error w)) (agda-verdict ss) ≡ rejects) ⊎
                  Some Stricter (site w m a v ∷ ss))
    reject-act kept w exact false false b _ ss exact fs p =
      skip false (reject-sound kept ss fs p)
    reject-act kept w strict false false b _ ss strict fs p =
      skip false (reject-sound kept ss fs p)
    reject-act kept w over false false b _ ss (over _ _) fs p =
      skip false (reject-sound kept ss fs p)
    reject-act kept w over true false b _ ss (over sees _) fs p with sees refl
    ... | ()
    -- A fatal exact warning: Agda stops there too.
    reject-act kept w exact true true true q ss exact fs p
      rewrite q = inj₂ (inj₁ refl)
    -- A benign exact warning, kept: an error warning rejects in Agda too.
    reject-act kept w exact true true false q ss exact fs p with error w in e
    ... | true rewrite q = inj₂ (inj₁ refl)
    ... | false rewrite q =
      skip-kept kept (reject-sound (or kept false) ss fs p)
    -- An undecided warning that is not fatal is ignored.
    reject-act kept w over a true false q ss (over _ e) fs p rewrite q | e =
      skip a (reject-sound kept ss fs p)
    reject-act kept w over a true true _ ss _ _ ()
    -- A strict site: Agda rejects too, unless the warning is benign.
    reject-act kept w strict true true b q ss strict fs p
      with or (fatal w) (error w) in r
    ... | true = inj₂ (inj₁ refl)
    ... | false = inj₂ (inj₂ (here (stricter refl refl r)))

    skip : ∀ a {kept s ss rest} →
           (kept ≡ true) ⊎ ((rest ≡ rejects) ⊎ Some Stricter ss) →
           (kept ≡ true) ⊎ ((raise a false rest ≡ rejects) ⊎ Some Stricter (s ∷ ss))
    skip true (inj₁ k) = inj₁ k
    skip true (inj₂ (inj₁ r)) = inj₂ (inj₁ r)
    skip true (inj₂ (inj₂ s)) = inj₂ (inj₂ (there s))
    skip false (inj₁ k) = inj₁ k
    skip false (inj₂ (inj₁ r)) = inj₂ (inj₁ r)
    skip false (inj₂ (inj₂ s)) = inj₂ (inj₂ (there s))

    skip-kept : ∀ kept {s ss rest} →
                (or kept false ≡ true) ⊎ ((rest ≡ rejects) ⊎ Some Stricter ss) →
                (kept ≡ true) ⊎ ((raise true false rest ≡ rejects) ⊎ Some Stricter (s ∷ ss))
    skip-kept kept p with or kept false | or-false kept
    skip-kept kept (inj₁ k) | _ | refl = inj₁ k
    skip-kept kept (inj₂ (inj₁ r)) | _ | refl = inj₂ (inj₁ r)
    skip-kept kept (inj₂ (inj₂ s)) | _ | refl = inj₂ (inj₂ (there s))

  reject-sound₀ : ∀ ss → Every Faithful ss → run false ss ≡ reject →
                  (agda-verdict ss ≡ rejects) ⊎ Some Stricter ss
  reject-sound₀ ss fs p with reject-sound false ss fs p
  ... | inj₁ ()
  ... | inj₂ r = r

  -- agx refuses only at an undecided warning that it sees and that is fatal.
  mutual
    refuse-at : ∀ kept ss → run kept ss ≡ refuse → Some Refused ss
    refuse-at false [] ()
    refuse-at true [] ()
    refuse-at kept (site w m a v ∷ ss) p = refuse-act kept w m a v (fatal w) refl ss p

    refuse-act : ∀ kept w m a v b → fatal w ≡ b → ∀ ss →
                 act kept w m v b ss ≡ refuse → Some Refused (site w m a v ∷ ss)
    refuse-act kept w m a false b _ ss p = there (refuse-at kept ss p)
    refuse-act kept w exact a true true _ ss ()
    refuse-act kept w exact a true false _ ss p =
      there (refuse-at (or kept (error w)) ss p)
    refuse-act kept w over a true true q ss _ = here (refused-at refl refl q)
    refuse-act kept w over a true false _ ss p = there (refuse-at kept ss p)
    refuse-act kept w strict a true b _ ss ()

------------------------------------------------------------------------
-- Each hypothesis is needed

-- One warning, made fatal by --warning=error, and benign without it.

module needed where

  data One : Set where
    one : One

  benign-fatal : One → Bool
  benign-fatal _ = true

  no-error : One → Bool
  no-error _ = false

  open verdicts One benign-fatal no-error
    using (run; site; exact; over; accept; reject; refuse; agda-verdict; accepts; rejects;
           Faithful; ⊥)

  -- Warning where agx's answer only over-approximates Agda's would reject a
  -- module that Agda accepts: a clause reached through another clause's
  -- split, where the variable's type is a datatype only after that split.
  inexact-warned : run false (site one exact false true ∷ []) ≡ reject
  inexact-warned = refl

  inexact-agda : agda-verdict (site one exact false true ∷ []) ≡ accepts
  inexact-agda = refl

  inexact-refused : run false (site one over false true ∷ []) ≡ refuse
  inexact-refused = refl

  -- An answer below Agda's would accept a module that Agda rejects: the
  -- variables after an absurd pattern, which agx never binds.
  unbound : run false (site one over true false ∷ []) ≡ accept
  unbound = refl

  unbound-agda : agda-verdict (site one over true false ∷ []) ≡ rejects
  unbound-agda = refl

  unbound-unfaithful : Faithful (site one over true false) → ⊥
  unbound-unfaithful (over sees _) with sees refl
  ... | ()

-- An error warning left undecided would be accepted without
-- --warning=error, where Agda rejects it at the end.

module needed-benign where

  open needed using (One; one)

  not-fatal : One → Bool
  not-fatal _ = false

  is-error : One → Bool
  is-error _ = true

  open verdicts One not-fatal is-error using (run; site; over; accept; agda-verdict; rejects)

  undecided-error : run false (site one over true true ∷ []) ≡ accept
  undecided-error = refl

  undecided-error-agda : agda-verdict (site one over true true ∷ []) ≡ rejects
  undecided-error-agda = refl

-- The applied record module exports the renamed field and its sibling.
module RecordRenaming where
  record Pair : Set where
    field left right : Bool

  record View : Set where
    field pair : Pair
    open Pair pair public using (right) renaming (left to first)

  renamed : (v : View) → View.first v ≡ Pair.left (View.pair v)
  renamed v = refl

  retained : (v : View) → View.right v ≡ Pair.right (View.pair v)
  retained v = refl
