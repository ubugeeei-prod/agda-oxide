let accepts, rejects = Source_cases.(accepts, rejects)

(* The names of a UI library that markup elaborates to, all left abstract. *)
let library =
  {|{-# OPTIONS --html-syntax #-}
module test where
open import Agda.Builtin.Bool using (Bool; true)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.List using (List; []; _∷_)
open import Agda.Builtin.Nat using (Nat)
open import Agda.Builtin.String using (String)
postulate
  View Tag Key Event Signal Prop Handler : Set
  p br button : Tag
  class hidden title button-type : Key
  click custom onCustom : Event
  constant : {A : Set} → A → Signal
  live : Signal
  attr : Key → Signal → Prop
  react : Event → Nat → Handler
  text : String → View
  show : Nat → View
  void : Tag → List Prop → List Handler → View
  element : Tag → List Prop → List Handler → List View → View
  suspense catch : View → View → View
  for : Nat → Nat → Nat → Nat → View
  nested : View → View
  Card : String → Nat → Bool → View
|}

let equal markup term =
  accepts ~bare:true
    (library ^ "law : html⟦" ^ markup ^ "⟧ ≡ " ^ term ^ "\nlaw = refl\n")

let refuses markup message =
  rejects ~bare:true
    (library ^ "view : View\nview = html⟦" ^ markup ^ "⟧\n")
    message

let register it =
  it "should apply the element of the library to its parts" (fun () ->
      equal "<br/>" "void br [] []";
      equal "<p>a{3}</p>" {|element p [] [] (text "a" ∷ show 3 ∷ [])|};
      equal "<p><><br/>b</></p>"
        {|element p [] [] (void br [] [] ∷ text "b" ∷ [])|});
  it "should separate properties from handlers in written order" (fun () ->
      equal {|<br className="a" onClick={1} hidden title={live} onCustom={2}/>|}
        {|void br
  (attr class (constant "a") ∷ attr hidden (constant true) ∷ attr title live ∷ [])
  (react click 1 ∷ react onCustom 2 ∷ [])|};
      equal {|<button type="b"></button>|}
        {|element button (attr button-type (constant "b") ∷ []) [] []|});
  it "should give the special tags their own functions" (fun () ->
      equal "<Suspense fallback={<br/>}><p></p></Suspense>"
        "suspense (void br [] []) (element p [] [] [])";
      equal "<ErrorBoundary fallback={<br/>}>{1}</ErrorBoundary>"
        "catch (void br [] []) (show 1)";
      equal "<For key={1} each={2} by={3}>{4}</For>" "for 3 1 2 4";
      equal {|<Card a="s" b={1} c/>|} {|nested (Card "s" 1 true)|});
  it "should name what a tag or an attribute lacks" (fun () ->
      refuses "<><br/><br/></>" "this fragment needs exactly one child here";
      refuses {|<br onClick="a"/>|}
        "the handler onClick needs an expression in {…}";
      refuses "<Suspense><br/></Suspense>"
        "<Suspense> takes one attribute, fallback={…}";
      refuses "<Suspense fallback={1}><br/><br/></Suspense>"
        "<Suspense> needs exactly one child element";
      refuses "<For each={1} key={2}>{3}</For>"
        "<For> takes each={…}, key={…} and by={…}, once each";
      refuses "<For each={1} key={2} by={3} at={4}>{5}</For>"
        "<For> takes each={…}, key={…} and by={…}, once each";
      refuses "<For each={1} key={2} by={3}><br/></For>" "<For> takes one child";
      refuses "<Card><br/></Card>" "<Card> is a component";
      rejects ~bare:true
        "{-# OPTIONS --html-syntax #-}\n\
         module test where\n\
         postulate View : Set\n\
         view : View\n\
         view = html⟦a⟧\n"
        "text must be in scope to use html syntax")
