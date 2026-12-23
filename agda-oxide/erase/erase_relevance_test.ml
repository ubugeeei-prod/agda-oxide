module Support = Erase_support_test

let describe = Test.describe
let assert_eq, require, fail = Test.(assert_eq, require, fail)

let run () =
  describe "run-time relevance" @@ fun it ->
  let lower, definition, header = Support.(lower, definition, header) in
  it "should drop type arguments from definitions and calls" (fun () ->
      let program =
        lower
          (header
         ^ "id : {A : Set} → A → A\nid x = x\nuse : Nat → Nat\nuse n = id n\n")
      in
      assert_eq ~expected:1 (List.length (definition program "id").parameters);
      match (definition program "use").body with
      | Erase.Return (Erase.Call (_, [ Erase.Local _ ])) -> ()
      | _ -> fail "expected a call with the natural argument only");
  it "should erase the type of a generalized variable" (fun () ->
      let program =
        lower ~roots:[ "count" ]
          (header
         ^ "open import Agda.Builtin.List using (List; []; _∷_)\n\
            variable A : Set\n\
            count : List A → Nat\n\
            count [] = 0\n\
            count (_ ∷ xs) = suc (count xs)\n")
      in
      assert_eq ~expected:1
        (List.length (definition program "count").parameters));
  it "should erase a datatype that no code inspects, and keep one that is"
    (fun () ->
      let program =
        lower ~roots:[ "use" ]
          (header
         ^ "data _≤_ : Nat → Nat → Set where\n\
           \  z≤n : ∀ {n} → zero ≤ n\n\
           \  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n\n\
            data Tag : Set where\n\
           \  left right : Tag\n\
            pick : Tag → Nat → Nat\n\
            pick left n = n\n\
            pick right n = suc n\n\
            bounded : (n : Nat) → zero ≤ n → Tag → Nat\n\
            bounded n p t = pick t n\n\
            use : Nat\n\
            use = bounded 3 z≤n right\n")
      in
      (* The bound is never matched, so it is not passed; the tag is. *)
      assert_eq ~expected:2
        (List.length (definition program "bounded").parameters));
  it "should not compile a function whose result is a proof" (fun () ->
      let program =
        lower ~roots:[ "use" ]
          (header
         ^ "open import Agda.Builtin.Equality using (_≡_; refl)\n\
            lemma : (n : Nat) → n + 0 ≡ n + 0\n\
            lemma n = refl\n\
            use : Nat → Nat\n\
            use n with lemma n\n\
            ... | refl = n\n")
      in
      require
        (List.for_all
           (fun (d : Erase.definition) -> d.agda_name <> "sample.lemma")
           (Erase.definitions program))
        "the proof is not compiled");
  it "should give constructors their datatype and retained fields" (fun () ->
      let program =
        lower
          "module sample where\n\
           open import Agda.Builtin.Equality using (_≡_; refl)\n\
           data Box (A : Set) : Set where\n\
          \  box : (x : A) → x ≡ x → Box A\n\
           wrap : {A : Set} → A → Box A\n\
           wrap x = box x refl\n"
      in
      match (definition program "wrap").body with
      | Erase.Return
          (Erase.Construct
            (Erase.Tagged { tag = 0; fields = 1; _ }, [ Erase.Local _ ])) ->
          ()
      | _ -> fail "expected a constructor with one retained field")
