{-# OPTIONS --safe --without-K --html-syntax --erasure #-}

-- A search box: `onInput={set query}` receives the input's value, and the
-- results follow the query through `debounce`, `async`, `<Suspense>` and
-- `<ErrorBoundary>`.
module search where

open import prelude.list using (List; []; _∷_)
open import prelude.string using (String; _++ˢ_)
open import ui.html using
  (Tag; Attr; Event; tag-name; attr-name; event-name; div; p; input; value; placeholder; input-event)

open import ui.availability using (only; network)

record Backend : Set where

open import ui.core Backend using
  ( Task; fetch; _>>=_; return; signal; observe; constant; async; debounce; set
  ; react; attr; text; show; element; void; suspense; catch; []; _∷_
  ; ClientView
  )

search-for : String → Task (only network) String
search-for query = fetch ("/search?q=" ++ˢ query)

search : ClientView
search = do
  query ← signal ""
  let results = async (debounce 200 (observe query)) search-for
  return html⟦
    <div>
      <input value={observe query} placeholder="Search" onInput={set query}/>
      <ErrorBoundary fallback={<p>Search failed.</p>}>
        <Suspense fallback={<p>Searching…</p>}>
          <p>Results: {results}</p>
        </Suspense>
      </ErrorBoundary>
    </div>
  ⟧

-- Names for the runtime.

tag : Tag → String
tag = tag-name

attribute : ∀ {t A} → Attr t A → String
attribute = attr-name

event : ∀ {t P} → Event t P → String
event = event-name
