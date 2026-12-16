let describe, equal_string, equal_int = Test.(describe, equal_string, equal_int)
let initialize, error_code = Lsp_fixture_test.(initialize, error_code)

let nat, open_text, command, proposed =
  Commands_test.(nat, open_text, command, proposed)

let list = "open import Agda.Builtin.List\n"

let run () =
  describe "lsp case split" @@ fun it ->
  it "should split a variable into its constructors as Agda does" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat ^ list
       ^ "f : Nat → Nat\nf n = ?\ng : List Nat → Nat\ng xs = {! xs !}\n");
      equal_string ~expected:"\"f zero = ?\\nf (suc n) = ?\""
        (proposed (command session "ag2o.caseSplit" "0" ~expression:"n"));
      equal_string ~expected:"\"g [] = ?\\ng (x ∷ xs) = ?\""
        (proposed (command session "ag2o.caseSplit" "1")));
  it "should bind the arguments when nothing is split" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "h : Nat → Nat → Nat\nh = ?\n");
      equal_string ~expected:"\"h x x₁ = ?\""
        (proposed (command session "ag2o.caseSplit" "0"));
      equal_string ~expected:"\"λ x x₁ → ?\""
        (proposed (command session "ag2o.refine" "0")));
  it "should omit impossible cases and write an absurd pattern" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session
        (nat
       ^ "data Fin : Nat → Set where\n\
         \  fz : {n : Nat} → Fin (suc n)\n\
         \  fs : {n : Nat} → Fin n → Fin (suc n)\n\
          k : Fin zero → Nat\n\
          k i = ?\n\
          m : Fin (suc zero) → Nat\n\
          m i = ?\n");
      equal_string ~expected:"\"k ()\""
        (proposed (command session "ag2o.caseSplit" "0" ~expression:"i"));
      (* Agda also omits [fs x], whose field has the empty type [Fin zero]. *)
      equal_string ~expected:"\"m fz = ?\\nm (fs x) = ?\""
        (proposed (command session "ag2o.caseSplit" "1" ~expression:"i")));
  it "should refuse what it cannot split" (fun () ->
      let session = Lsp.create () in
      ignore (initialize session);
      open_text session (nat ^ "f : Nat → Nat\nf n = suc ?\n");
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.caseSplit" "0" ~expression:"n"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.caseSplit" "0" ~expression:"y")))
