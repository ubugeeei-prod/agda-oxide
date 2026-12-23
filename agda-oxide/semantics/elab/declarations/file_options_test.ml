let accepts, rejects = Source_cases.(accepts, rejects)

let register it =
  it "should ensure that options restrict what is accepted" (fun () ->
      accepts ~options:"{-# OPTIONS --safe --without-K #-}\n" "x : ℕ\nx = 0\n";
      rejects ~options:"{-# OPTIONS --safe #-}\n" "postulate\n  A : Set\n"
        "postulates are not allowed with --safe";
      accepts "postulate\n  A : Set\n";
      (* Later options override earlier ones. *)
      let uip = "uip : (x : ℕ) (p : x ≡ x) → p ≡ refl\nuip x refl = refl\n" in
      rejects ~options:"{-# OPTIONS --with-K --without-K #-}\n" uip "without K";
      accepts ~options:"{-# OPTIONS --with-K #-}\n" uip;
      (* Prop is named only with --prop, and a later --no-prop hides it. *)
      accepts ~options:"{-# OPTIONS --prop #-}\n" "data E : Prop where\n";
      rejects "data E : Prop where\n" "not in scope: Prop";
      rejects ~options:"{-# OPTIONS --prop --no-prop #-}\n"
        "open import Agda.Primitive\ndata E : Prop where\n" "Prop is disabled";
      (* In Agda, --with-K after --without-K turns erased matches back on,
         which enables erasure, as --erasure does. *)
      accepts ~options:"{-# OPTIONS --without-K --with-K #-}\n" "";
      accepts ~options:"{-# OPTIONS --erasure #-}\n" "");
  it "should ensure that options that cannot be honoured are refused" (fun () ->
      rejects ~options:"{-# OPTIONS --type-in-type #-}\n" ""
        "unsupported: option";
      rejects ~options:"{-# OPTIONS --rewriting --confluence-check #-}\n" ""
        "unsupported: option --confluence-check";
      rejects ~options:"{-# OPTIONS --no-load-primitives #-}\n" ""
        "unsupported: option --no-load-primitives";
      (* The prelude selects every retained name explicitly. A later
         import may still raise an undecided fatal warning. *)
      let strict = "{-# OPTIONS -Werror #-}\n" in
      accepts ~options:strict "";
      rejects ~options:strict "import Agda.Builtin.Nat public\n"
        "unsupported: --warning=error, as agx does not decide the warning \
         UselessPublic";
      let exact = "{-# OPTIONS --exact-split -W error #-}\n" in
      accepts ~options:exact "";
      rejects ~options:exact
        "open import Agda.Builtin.Bool renaming (true to false)\n"
        "[ClashesViaRenaming] Name clashes introduced by `renaming': false";
      accepts
        ~options:
          "{-# OPTIONS --warning=noUserWarning -WnoUnreachableClauses #-}\n"
        "")
