let describe, require, equal_int = Test.(describe, require, equal_int)
let equal_string, fail, assert_eq = Test.(equal_string, fail, assert_eq)

let () =
  describe "concrete" @@ fun it ->
  let parse text = Parse.parse (Lex.scan (Source.of_string text)) in
  it "should split the preamble from the body at the header" (fun () ->
      let file =
        parse
          "{-# OPTIONS --safe #-}\n\
           open import A\n\
           module M (X : Set) where\n\
           y : X\n"
      in
      equal_int ~expected:2 (List.length (Concrete.preamble file));
      equal_int ~expected:1 (List.length (Concrete.declarations file));
      (match Concrete.header file with
      | Some (name, [ parameter ]) ->
          equal_string ~expected:"M"
            (Concrete.name_text (Concrete.tokens file) name);
          equal_int ~expected:1 (List.length parameter.names)
      | _ -> fail "the header was not kept");
      let plain = parse "y : X\n" in
      assert_eq ~expected:None (Concrete.header plain);
      assert_eq ~expected:[] (Concrete.preamble plain));
  it "should retain just the parsed relevance attributes in source order"
    (fun () ->
      let file = parse "f : @irr A → (@irrelevant x : B) → C\nf a b@c = a\n" in
      assert_eq ~expected:None (Concrete.first_erasure file);
      assert_eq ~expected:[ "irr"; "irrelevant" ]
        (List.map
           (fun token -> Lex.text (Concrete.tokens file) (token + 1))
           (Concrete.relevance_attributes file)));
  it "should keep child intervals inside their parent" (fun () ->
      let rec intervals (expr : Concrete.expr) =
        require (expr.first <= expr.last) "a node ends before it starts";
        let inside (child : Concrete.expr) =
          require
            (expr.first <= child.first && child.last <= expr.last)
            "a child lies outside its parent";
          intervals child
        in
        match expr.form with
        | Concrete.Raw_app atoms -> List.iter inside atoms
        | Concrete.Paren inner
        | Concrete.Braces inner
        | Concrete.Double_braces inner
        | Concrete.Dot inner
        | Concrete.Named (_, inner)
        | Concrete.As (_, inner) ->
            inside inner
        | Concrete.Arrow (domain, codomain)
        | Concrete.Erased_arrow (_, domain, codomain) ->
            inside domain;
            inside codomain
        | Concrete.Lambda (_, body) | Concrete.Pi (_, body) -> inside body
        | Concrete.Record_expr fields ->
            List.iter (fun (_, value) -> inside value) fields
        | Concrete.Record_update (original, fields) ->
            inside original;
            List.iter (fun (_, value) -> inside value) fields
        | Concrete.Record_from_modules (fields, modules) ->
            List.iter (fun (_, value) -> inside value) fields;
            List.iter
              (fun (entry : Concrete.module_assignment) ->
                inside entry.module_name;
                List.iter inside entry.arguments)
              modules
        | _ -> ()
      in
      let signature text =
        match Concrete.declarations (parse text) with
        | [ { decl = Concrete.Signature { type_; _ }; _ } ] -> type_
        | _ -> fail "expected one signature"
      in
      List.iter
        (fun text -> intervals (signature text))
        [
          "f : (A : Set) → A → A";
          "f : {x y : A} → (g (h x) y ≡ z) → .(w : B) → C";
          "f : ∀ {n} m → P (λ k → k + m) n";
          "f : R (record { a = x ; b = y z })";
          "f : R (record (make x) { a = y z })";
          "f : {@0 A : Set} → @erased {{ A }} → A";
        ]);
  it "should point declarations at their first token" (fun () ->
      let file = parse "a : A\n\ndata D : Set where\n  c : D\n" in
      let tokens = Concrete.tokens file in
      List.iter2
        (fun (declaration : Concrete.declaration) spelling ->
          equal_string ~expected:spelling (Lex.text tokens declaration.token))
        (Concrete.declarations file)
        [ "a"; "data" ]);
  it "should copy spellings exactly" (fun () ->
      let file = parse "open import Data.Nat.Base as ℕ\nx : ℕ.ℕ\n" in
      let tokens = Concrete.tokens file in
      match Concrete.declarations file with
      | [
       { decl = Concrete.Import { name; _ }; _ };
       { decl = Concrete.Signature { type_; _ }; _ };
      ] ->
          equal_string ~expected:"Data.Nat.Base"
            (Concrete.name_text tokens name);
          equal_string ~expected:"ℕ.ℕ" (Concrete.name_text tokens type_);
          require (type_.first < type_.last) "a qualified name is one token"
      | _ -> fail "unexpected declarations");
  it "should retain erasure independently of visibility and relevance"
    (fun () ->
      let file =
        parse
          "variable\n  @0 ℓ : Level\nf : .(@erased A : Set ℓ) → @0 {{ A }} → A"
      in
      let tokens = Concrete.tokens file in
      match Concrete.declarations file with
      | [
       {
         decl =
           Concrete.Block
             ( Concrete.Variable,
               [ { decl = Signature { erasure = Some level; _ }; _ } ] );
         _;
       };
       {
         decl =
           Signature
             {
               erasure = None;
               type_ =
                 {
                   form =
                     Pi
                       ( [ { irrelevant = true; erasure = Some parameter; _ } ],
                         {
                           form =
                             Erased_arrow
                               (domain, { form = Double_braces _; _ }, _);
                           _;
                         } );
                   _;
                 };
               _;
             };
         _;
       };
      ] ->
          equal_int ~expected:level.at
            (Option.get (Concrete.first_erasure file));
          List.iter
            (fun ((annotation : Concrete.erasure), spelling) ->
              equal_string ~expected:"@" (Lex.text tokens annotation.at);
              equal_string ~expected:spelling
                (Lex.text tokens annotation.annotation))
            [ (level, "0"); (parameter, "erased"); (domain, "0") ]
      | _ -> fail "erasure annotations or their binder modes were lost")
