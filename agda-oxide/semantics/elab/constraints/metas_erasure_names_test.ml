let options = "{-# OPTIONS --erasure --without-K #-}\n"
let accepts source = Source_cases.accepts ~bare:true ~options source
let rejects source = Source_cases.rejects ~bare:true ~options source

let shared =
  {|postulate
  @0 hidden : Set
  Base : Set
  Pair : Set → Set → Set
  P : Set → Set
  infer : {X : Set} → P X
|}

let register it =
  it "should not evaluate the types of a solution without erased names"
    (fun () ->
      let steps options =
        let source =
          options
          ^ {|open import Agda.Builtin.Nat using (Nat; zero; suc)
postulate
  Base Index : Set
  P : Index → Set
  infer : {i : Index} → P i
slow : Nat → Set
slow zero = Base → Base
slow (suc n) = slow n
postulate use : (n : Nat) → slow n → Index
test : P (use 1000 (λ x → x))
test = infer
|}
        in
        Source_cases.least_steps ~limit:100_000 (fun max_steps ->
            Check.run ~max_steps (Source.of_string source))
      in
      (* Reading [slow 1000] again would take 1,000 steps. *)
      Test.require
        (steps options < steps "" + 100)
        "the erasure check evaluated a type");
  it "should find an erased name below every part of a solution" (fun () ->
      List.iter
        (fun (context, usable) ->
          let source leaf =
            Printf.sprintf
              "%s\n\
               module _ (F : (Set → Set) → Set) where\n\
              \  test : P (%s)\n\
              \  test = infer\n"
              shared (context leaf)
          in
          accepts (source "Base");
          if usable then accepts (source "hidden")
          else rejects (source "hidden") "erase")
        [
          ((fun x -> "Pair Base " ^ x), false);
          ((fun x -> "F λ X → Pair X " ^ x), false);
          ((fun x -> "(X : Base) → " ^ x), false);
          ((fun x -> x ^ " → Base"), false);
          (* The domain of an erased input is erased. *)
          ((fun x -> "(@0 _ : " ^ x ^ ") → Base"), true);
        ]);
  it "should leave erased variables to the check with types" (fun () ->
      let source quantity body =
        Printf.sprintf
          {|%s
data Box (@0 A : Set) : Set where
  box : Box A
test : (%s X : Set) → P %s
test X = infer
|}
          shared quantity body
      in
      accepts (source "" "X");
      rejects (source "@0" "X") "unsolved metavariable";
      accepts (source "@0" "(Box X)"))
