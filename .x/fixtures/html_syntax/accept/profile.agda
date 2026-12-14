{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- expect: accept
-- An asynchronous profile inside `<ErrorBoundary>` and `<Suspense>`, whose
-- fallbacks are elements in braces, and a child component.
module profile where

open import prelude.list using (List; []; _∷_)
open import prelude.nat using (ℕ; suc)
open import prelude.string using (String; _++ˢ_; from-list; show-ℕ)
open import ui.html using (div; p; h1; a; section; button; href; click)

open import ui.availability using (only; network)

record Backend : Set where

open import ui.core Backend using
  ( Task; Client; View; done; fetch; _>>=_; return; signal; observe; constant
  ; _<$>_; async; modify; react; attr; text; show; element; suspense; catch
  ; nested; []; _∷_; ClientView
  )

decimal : ℕ → String
decimal n = from-list (show-ℕ n)

record User : Set where
  field
    name : String
    avatar : String

fetch-user : ℕ → Task (only network) User
fetch-user n = do
  body ← fetch ("/users/" ++ˢ decimal n)
  done (record { name = body ; avatar = "/avatars/" ++ˢ decimal n })

-- A component that takes its title as an attribute.
Heading : ∀ {R} → String → Client R (View R _ _ _)
Heading title = return html⟦<h1>{constant title}</h1>⟧

profile : ClientView
profile = do
  user-id ← signal 1
  let user = async (observe user-id) fetch-user
  return html⟦
    <div>
      <Heading title="Profile"/>
      <button onClick={modify user-id suc}>Next User</button>
      <ErrorBoundary fallback={<p>Could not load the user.</p>}>
        <Suspense fallback={<p>Loading…</p>}>
          <section>
            <a href={User.avatar <$> user}>Avatar</a>
            <h1>{User.name <$> user}</h1>
          </section>
        </Suspense>
      </ErrorBoundary>
    </div>
  ⟧
