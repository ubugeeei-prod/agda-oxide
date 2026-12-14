{-# OPTIONS --without-K #-}

-- JavaScript effects. A value of `JS A` is an action that the host runs
-- for a result of type A; compiled, it is a JavaScript thunk `() => a`.
-- These postulates are trusted: their meaning is the JavaScript below, which
-- the checker cannot see, and every program that uses them lists them in its
-- output header. A safe module cannot import this one.
module ffi_js.effect where

open import Agda.Builtin.Unit using (⊤)

infixl 1 _>>=_ _>>_

postulate
  JS : Set → Set
  pure : {A : Set} → A → JS A
  _>>=_ : {A B : Set} → JS A → (A → JS B) → JS B

{-# COMPILE JS JS = undefined #-}
{-# COMPILE JS pure = _ => a => () => a #-}
{-# COMPILE JS _>>=_ = _ => _ => m => k => () => k(m())() #-}

-- The same effects compiled to WebAssembly: an action is a closure that
-- runs when it is applied (decision 1366).
{-# COMPILE WASM JS = erased #-}
{-# COMPILE WASM pure = pure #-}
{-# COMPILE WASM _>>=_ = bind #-}

_>>_ : {A B : Set} → JS A → JS B → JS B
m >> n = m >>= λ _ → n

map : {A B : Set} → (A → B) → JS A → JS B
map f m = m >>= λ a → pure (f a)
