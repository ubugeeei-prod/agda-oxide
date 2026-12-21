let describe, assert_eq = Test.(describe, assert_eq)
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "with-clause relevance" @@ fun it ->
  it "should carry the surviving fields of a refined pair into a with-function"
    (fun () ->
      let source ?(quantity = "") rhs =
        Printf.sprintf
          {|{-# OPTIONS --safe --without-K --erasure #-}
module Demo where
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Unit using (⊤; tt)

data Sum (A B : Set) : Set where
  left : A → Sum A B
  right : B → Sum A B

record Pointed : Set₁ where
  constructor pt
  field Carrier : Set
        point : Carrier
open Pointed
Two = Sum ⊤ ⊤

dec : (x : Two) → Sum (x ≡ left tt) (x ≡ right tt)
dec (left tt) = left refl
dec (right tt) = right refl

record Bundle : Set₁ where
  constructor box
  field base : Pointed
        %stag : Carrier base → Two
open Bundle

test : (p : Bundle) → Carrier (base p) ≡ Two → Carrier (base p)
test p refl with dec (tag p (left tt)) | dec (tag p (right tt))
... | left a | left b = point (base p)
... | _ | _ = %s
|}
          quantity rhs
      in
      accepts ~bare:true
        (source "tag p (point (base p))"
        ^ {|

id-test : test (box (pt Two (left tt)) (λ x → x)) refl ≡ left tt
id-test = refl

const-test : test (box (pt Two (right tt)) (λ _ → left tt)) refl ≡ right tt
const-test = refl
|}
        );
      rejects ~bare:true (source "tt") "!=<";
      rejects ~bare:true (source "a") "not in scope";
      rejects ~bare:true
        (source ~quantity:"@0 " "point (base p)")
        "DefinitionIsErased");
  let hidden body =
    {|{-# OPTIONS --safe --without-K #-}
module Demo where
open import Agda.Builtin.Bool using (Bool; true; false)
open import Agda.Builtin.Nat using (Nat; zero)
open import Agda.Builtin.Sigma using (Σ; _,_)
record Hide (A : Set) : Set where
  constructor [_]
  field .out : A
|}
    ^ body
  in
  it
    "should check fresh irrelevant fields in a with-clause at their own \
     relevance" (fun () ->
      let source body =
        hidden
          ({|from : Nat → Hide Nat
from n = [ n ]
ignore : .Nat → Nat
ignore _ = zero
|}
         ^ body)
      in
      let pick rhs =
        source
          ("pick : Nat → Hide Nat\npick n .Hide.out with from n\n... | [ x ] = "
         ^ rhs ^ "\n")
      in
      let diagnostic =
        "x is irrelevant, so it cannot be used in a relevant position"
      in
      let direct = Source.of_string (pick "x") in
      let ignored = Source.of_string (pick "ignore x") in
      List.iter
        (fun eval_mode ->
          let check max_steps = Check.run ~eval_mode ~max_steps in
          let error = Result.get_error (check 2_000 direct) in
          assert_eq ~expected:Check.Typing error.kind;
          assert_eq ~expected:diagnostic error.message;
          let steps =
            Source_cases.least_steps ~limit:2_000 (fun steps ->
                check steps ignored)
          in
          ignore (Result.get_ok (check steps ignored));
          assert_eq ~expected:Check.Resource
            (Result.get_error (check (steps - 1) ignored)).kind;
          assert_eq ~expected:Check.Resource
            (Result.get_error (check 32 direct)).kind)
        Term.[ Reference; Cached; Native; Projection ];
      rejects ~bare:true
        (source
           {|pair : Nat → Hide (Σ Nat (λ _ → Nat))
pair n = [ n , n ]
pick : Nat → Hide Nat
pick n .Hide.out with pair n
... | [ (x , y) ] = y
|})
        "cannot match on an irrelevant argument";
      rejects ~bare:true
        (source
           {|pick : Bool → Nat → Hide Nat
pick b n .Hide.out with from n
... | [ x ] with b
... | true = x
... | false = n
|})
        diagnostic;
      rejects ~bare:true
        (source {|.pick : Nat → Nat
pick n with from n
... | [ x ] = x
|})
        diagnostic);
  it "should keep evidence inherited from an irrelevant projection" (fun () ->
      let pair body =
        hidden
          ({|pick : Bool → Hide (Σ Nat (λ _ → Nat)) → Hide Nat
pick b [ (x , y) ] .Hide.out with b
... | true = |}
         ^ body ^ "\n... | false = zero\n")
      in
      accepts ~bare:true (pair "zero");
      accepts ~bare:true (pair "y");
      accepts ~bare:true
        (hidden
           {|.global : Nat
global = zero
pick : Bool → Hide Nat → Hide Nat
pick b [ x ] .Hide.out with b
... | true = x
... | false = global
|});
      accepts ~bare:true
        (hidden
           {|module _ .(evidence : Nat) where
  use : Bool → Hide Nat
  use b .Hide.out with b
  ... | true = evidence
  ... | false = zero
|}));
  it "should distinguish inherited evidence from a fresh dependent field"
    (fun () ->
      let pick rhs =
        hidden
          ({|data Choice : Bool → Set where
  yes : Choice true
  no : Choice false
Payload : Bool → Set
Payload true = Nat
Payload false = Σ Nat (λ _ → Nat)
keep : Hide Nat → Hide Nat
keep [ n ] .Hide.out = n
pick : {b : Bool} → Choice b → Hide (Payload b) → Hide Nat
pick yes [ n ] .Hide.out = n
pick no [ (first , second) ] .Hide.out with keep [ second ]
... | [ n ] = |}
         ^ rhs ^ "\n")
      in
      accepts ~bare:true (pick "zero");
      rejects ~bare:true (pick "n")
        "n is irrelevant, so it cannot be used in a relevant position")
