let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should skip the termination check under --no-termination-check" (fun () ->
      (* Pinned Agda 2.8.0 accepts this module without a warning. Its
         [termMutual] does nothing, so [stuck zero] still unfolds. *)
      let source =
        "stuck : ℕ → ℕ\n\
         stuck zero = zero\n\
         stuck (suc n) = stuck (suc n)\n\
         law : stuck zero ≡ zero\n\
         law = refl\n"
      in
      accepts ~options:"{-# OPTIONS --no-termination-check #-}\n" source;
      rejects source "termination checking failed for stuck";
      rejects ~options:"{-# OPTIONS --safe --no-termination-check #-}\n" source
        "--safe mode does not allow OPTIONS pragma --no-termination-check";
      (* A later option turns the check back on. *)
      rejects
        ~options:
          "{-# OPTIONS --no-termination-check #-}\n\
           {-# OPTIONS --termination-check #-}\n"
        source "termination checking failed for stuck");
  it "should defer an unused recursive field when termination is disabled"
    (fun () ->
      let options = "{-# OPTIONS --no-termination-check #-}\n" in
      let source result =
        {|
data Pair : Set where
  pair : ℕ → ℕ → Pair
first : Pair → ℕ
first (pair x y) = x
repeat : ℕ → ℕ
repeat n = first (pair n (repeat (suc n)))
law : repeat zero ≡ |}
        ^ result ^ "\nlaw = refl\n"
      in
      accepts ~options (source "zero");
      rejects ~options (source "suc zero") "!=<";
      rejects (source "zero") "termination checking failed for repeat");
  it "should observe the outer constructor of a recursive instance" (fun () ->
      let source pragma result =
        Printf.sprintf
          {|
data Fuel : Set where
  stop : Fuel
  more : {{Fuel}} → Fuel
instance
  %s
  fuel : Fuel
  fuel = more {{fuel}}
take : Fuel → ℕ
take stop = zero
take (more {{_}}) = suc zero
law : take fuel ≡ %s
law = refl
|}
          pragma result
      in
      let pragma = "{-# TERMINATING #-}" in
      accepts (source pragma "suc zero");
      let proof endpoint =
        source pragma "suc zero" ^ "\nGoal : Set\nproof : Goal\nGoal = fuel ≡ "
        ^ endpoint ^ "\nproof = refl\n"
      in
      accepts (proof "_");
      rejects (proof "stop") "!=<";
      rejects
        (proof "_" ^ "loop : ℕ → ℕ\nloop n = loop n\n")
        "termination checking failed";
      rejects (source pragma "zero") "!=<";
      rejects (source "" "suc zero") "termination checking failed");
  it "should exhaust resources when a recursive call is demanded" (fun () ->
      let options = "{-# OPTIONS --no-termination-check #-}\n" in
      let source =
        "loop : ℕ → ℕ\n\
         loop n = loop (suc n)\n\
         bad : loop zero ≡ zero\n\
         bad = refl\n"
      in
      match Source_cases.check ~options source with
      | Error { Check.kind = Check.Resource; _ } -> ()
      | _ -> Test.failf "expected a resource diagnostic")
