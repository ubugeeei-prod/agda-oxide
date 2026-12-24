let accepts, rejects = Source_cases.(accepts, rejects)
let run = Metaprograms_sources_test.run

(* A macro that fills its hole with the call [built]. *)
let filled ~options ~equality ~built body =
  let lines =
    [
      "{-# OPTIONS --safe " ^ options ^ " #-}";
      "module Demo where";
      "open import Agda.Builtin.Nat using (Nat; zero; suc)";
      "open import Agda.Builtin.List using ([]; _∷_)";
      "open import Agda.Builtin.Unit using (⊤)";
      "open import Agda.Builtin.Reflection";
      equality;
      "data Token : Set where";
      "  token other : Token";
      "plain : Term → Arg Term";
      "plain = arg (arg-info visible (modality relevant quantity-ω))";
      body;
      "macro";
      "  fill : Term → TC ⊤";
      "  fill hole = unify hole (" ^ built ^ ")";
    ]
  in
  fun uses -> Source.of_string (String.concat "\n" (lines @ uses @ [ "" ]))

let check max_steps source = Check.run ~max_steps ~path:"Demo.agda" source

(* A proof whose computation doubles with each step. *)
let slow_proof =
  {|refl : {x : Token} → x ≡ x
refl {x} i = x
join : {x : Token} → x ≡ x → x ≡ x → x ≡ x
join {token} p q = p
join {other} p q = q
prove : (n : Nat) {y : Token} (x : Token) → x ≡ x
prove zero x = refl
prove (suc n) {y} x = join (prove n {y} x) (prove n {y} x)|}

let prove y =
  "def (quote prove) (plain (lit (nat 17)) ∷ " ^ y ^ "plain unknown ∷ [])"

let hidden_token =
  "arg (arg-info hidden (modality relevant quantity-ω)) (con (quote token) []) \
   ∷ "

let cubical_path =
  "open import Agda.Primitive.Cubical using (i0)\n\
   open import Agda.Builtin.Cubical.Path using (_≡_)"

let register it =
  it "should quote a named instance without unfolding its numeric field"
    (fun () ->
      let source name =
        Printf.sprintf
          {|
open import Agda.Builtin.Nat using (Nat; zero; suc)
open import Agda.Builtin.Unit using (⊤)
open import Agda.Builtin.List using ([]; _∷_)
open import Agda.Builtin.Equality using (_≡_; refl)
open import Agda.Builtin.Reflection using (Term; TC; def; con; unify; typeError; strErr; bindTC; inferType; arg)

record Source : Set where
  field value : Nat
open Source {{...}} using (value)
instance
  source : Source
  source = record { value = zero }
f : ∀ {a} {A : Set a} {{s : Source}} → A → A
f n = n
macro
  inspect : Term → Term → TC ⊤
  inspect (def _ (_ ∷ _ ∷ arg _ (def (quote %s) []) ∷ _ ∷ [])) h = unify h (con (quote refl) [])
  inspect _ h = typeError (strErr "wrong instance" ∷ [])
test : zero ≡ zero
test = inspect (f zero)
|}
          name
      in
      accepts ~bare:true (source "source");
      rejects ~bare:true (source "f") "wrong instance");
  it "should check the terms that a tactic unifies" (fun () ->
      rejects (run "unify h (lit (string \"three\"))") "!=<";
      rejects (run "unify h unknown") "unsolved";
      rejects (run "returnTC tt") "unsolved";
      rejects (run "unify h (var 0 [])") "a reflected variable is out of scope";
      rejects
        (run "unify h (def (quote zero) [])")
        "def applied to a constructor";
      rejects
        (run "unify h (con (quote ℕ) [])")
        "con applied to a name that is no constructor";
      rejects (run "unify (lit (nat 1)) (lit (nat 2))") "1 != 2");
  it "should keep the call of a proof that takes long to compute" (fun () ->
      let proof options built =
        filled ~options ~equality:cubical_path ~built:(prove built) slow_proof
      in
      let use index result =
        Printf.sprintf "use%d : (x : Token) → x ≡ %s\nuse%d x = fill" index
          result index
      in
      List.iter
        (fun options ->
          let source = proof options hidden_token in
          (* Each use took over 250,000 steps when it was computed. *)
          ignore
            (Result.get_ok (check 250_000 (source [ use 0 "x"; use 1 "x" ])));
          let refuse source message =
            let error = Result.get_error (check 250_000 source) in
            Test.assert_eq ~expected:Check.Typing error.kind;
            Test.require (Test.contains error.message message) error.message
          in
          refuse (source [ use 0 "other" ]) "!=<";
          refuse (proof options "" [ use 0 "x" ]) "unsolved metavariable";
          (* The arguments differ, so the uses in the clauses decide. Ordinary
             inference stores this proof without its name. *)
          if String.ends_with ~suffix:"--lossy-unification" options then
            refuse
              (source
                 [
                   "end : {x : Token} → x ≡ x → Token";
                   "end p = p i0";
                   "stuck : (b x : Token) → Token";
                   "stuck token x = end {x} fill";
                   "stuck other x = x";
                   "differ : (b : Token) → stuck b token ≡ stuck b other";
                   "differ b i = stuck b token";
                 ])
              "!=")
        [ "--cubical"; "--cubical --lossy-unification" ]);
  it "should compute the data that a tactic builds" (fun () ->
      let body =
        {|slow : Nat → Token → Token
slow zero x = x
slow (suc n) x = slow n (slow n x)
make : Nat → Token
make n = slow n token
data Same (x : Token) : Token → Set where
  same : Same x x|}
      in
      let use index =
        Printf.sprintf "p%d : Same (use %d) token\np%d = same" index index index
      in
      (* The uses would take 130,000 steps if each computed the call. *)
      ignore
        (Result.get_ok
           (check 20_000
              (filled ~options:"--lossy-unification" ~equality:""
                 ~built:"def (quote make) (plain (lit (nat 11)) ∷ [])" body
                 ("use : Nat → Token\nuse x = fill" :: List.init 8 use)))))
