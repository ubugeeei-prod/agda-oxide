let describe, equal_string, equal_int = Test.(describe, equal_string, equal_int)
let initialize, error_code = Lsp_fixture_test.(initialize, error_code)

let nat, open_text, command, proposed =
  Commands_test.(nat, open_text, command, proposed)

let list = "open import Agda.Builtin.List\n"

let fin =
  "data Fin : Nat → Set where\n\
  \  fz : {n : Nat} → Fin (suc n)\n\
  \  fs : {n : Nat} → Fin n → Fin (suc n)\n"

(* The clauses a split of the goal writes, one per line. *)
let split session ?expression goal =
  proposed (command session "ag2o.caseSplit" goal ?expression)

let session text =
  let session = Lsp.create () in
  ignore (initialize session);
  open_text session text;
  session

(* Each expectation below is the clause list pinned Agda 2.8.0 answers to
   Cmd_make_case on the same source, unless a comment says otherwise. *)
let run () =
  describe "lsp case split" @@ fun it ->
  it "should split a variable into its constructors as Agda does" (fun () ->
      let session =
        session
          (nat ^ list
         ^ "f : Nat → Nat\nf n = ?\ng : List Nat → Nat\ng xs = {! xs !}\n")
      in
      equal_string ~expected:"\"f zero = ?\\nf (suc n) = ?\""
        (split session "0" ~expression:"n");
      equal_string ~expected:"\"g [] = ?\\ng (x ∷ xs) = ?\"" (split session "1"));
  it "should split several variables and nested patterns" (fun () ->
      let session =
        session
          (nat
         ^ "g : Nat → Nat → Nat\n\
            g n k = ?\n\
            a : Nat → Nat\n\
            a (suc n) = ?\n\
            a zero = zero\n")
      in
      equal_string
        ~expected:
          "\"g zero zero = ?\\ng zero (suc k) = ?\\ng (suc n) zero = ?\\ng \
           (suc n) (suc k) = ?\""
        (split session "0" ~expression:"n k");
      equal_string ~expected:"\"a (suc zero) = ?\\na (suc (suc n)) = ?\""
        (split session "1" ~expression:"n"));
  it "should bind the arguments when nothing is split" (fun () ->
      let session = session (nat ^ "h : Nat → Nat → Nat\nh = ?\n") in
      equal_string ~expected:"\"h x x₁ = ?\"" (split session "0");
      equal_string ~expected:"\"λ x x₁ → ?\""
        (proposed (command session "ag2o.refine" "0")));
  it "should keep the right-hand side around the goal" (fun () ->
      let session =
        session
          (nat
         ^ "f : Nat → Nat\n\
            f n = suc {! n !}\n\
            d : Nat → Nat → Nat\n\
            d n = λ x → ?\n" ^ "q : Nat → Nat\nq n =\n  suc ?\n")
      in
      equal_string ~expected:"\"f zero = suc ?\\nf (suc n) = suc ?\""
        (split session "0" ~expression:"n");
      equal_string ~expected:"\"d zero = λ x → ?\\nd (suc n) = λ x → ?\""
        (split session "1" ~expression:"n");
      (* Agda reprints the clause on one line; the layout is kept here. *)
      equal_string ~expected:"\"q zero =\\n  suc ?\\nq (suc n) =\\n  suc ?\""
        (split session "2" ~expression:"n"));
  it "should omit impossible and empty cases and write absurd patterns"
    (fun () ->
      let session =
        session
          (nat ^ fin
         ^ "k : Fin zero → Nat\n\
            k i = ?\n\
            m : Fin (suc zero) → Nat\n\
            m i = ?\n\
            t : Fin (suc zero) → Fin (suc zero) → Nat\n\
            t i j = ?\n\
            h : {n : Nat} → Fin n → Nat\n\
            h {n} i = ?\n\
            data ⊥ : Set where\n\
            e : ⊥ → Nat → Nat\n\
            e x n = ?\n")
      in
      equal_string ~expected:"\"k ()\"" (split session "0" ~expression:"i");
      (* [fs x] is omitted: its field has the empty type [Fin zero]. *)
      equal_string ~expected:"\"m fz = ?\"" (split session "1" ~expression:"i");
      equal_string ~expected:"\"t fz j = ?\""
        (split session "2" ~expression:"i");
      equal_string ~expected:"\"t fz fz = ?\""
        (split session "2" ~expression:"i j");
      (* [h {zero} i] is omitted: [i] then has the empty type [Fin zero]. *)
      equal_string ~expected:"\"h {suc n} i = ?\""
        (split session "3" ~expression:"n");
      equal_string ~expected:"\"h {n} fz = ?\\nh {n} (fs i) = ?\""
        (split session "3" ~expression:"i");
      (* Every case is empty, so every case is kept. *)
      equal_string ~expected:"\"e x zero = ?\\ne x (suc n) = ?\""
        (split session "4" ~expression:"n"));
  it "should bring a hidden variable into scope instead of splitting it"
    (fun () ->
      let session =
        session (nat ^ fin ^ "h : {n : Nat} → Fin n → Nat\nh i = ?\n")
      in
      equal_string ~expected:"\"h {n} i = ?\""
        (split session "0" ~expression:"n"));
  it "should split with-patterns and expand an ellipsis" (fun () ->
      let session =
        session (nat ^ "w : Nat → Nat\nw n with n\n... | k = ?\n")
      in
      equal_string ~expected:"\"... | zero = ?\\n... | suc k = ?\""
        (split session "0" ~expression:"k");
      equal_string ~expected:"\"w zero | k = ?\\nw (suc n) | k = ?\""
        (split session "0" ~expression:"n"));
  it "should name fields as Agda does" (fun () ->
      let session =
        session
          (nat ^ list
         ^ "open import Agda.Builtin.Sigma\n\
            x : Nat\n\
            x = 1\n\
            g : List Nat → Nat\n\
            g ys = ?\n\
            data T : Set where\n\
           \  leaf : T\n\
           \  node : T → Nat → T → T\n\
            f : T → Nat\n\
            f t = ?\n\
            p : Σ Nat (λ _ → Nat) → Nat\n\
            p s = ?\n")
      in
      (* The tail is named after the split variable; [x] is in scope. *)
      equal_string ~expected:"\"g [] = ?\\ng (x₁ ∷ ys) = ?\""
        (split session "0" ~expression:"ys");
      equal_string ~expected:"\"f leaf = ?\\nf (node t x₁ t₁) = ?\""
        (split session "1" ~expression:"t");
      equal_string ~expected:"\"p (fst₁ , snd₁) = ?\""
        (split session "2" ~expression:"s"));
  it "should split records into their constructor or record syntax" (fun () ->
      let session =
        session
          (nat
         ^ "record R : Set where\n\
           \  constructor mk\n\
           \  field a b : Nat\n\
            u : R → Nat\n\
            u r = ?\n\
            record S : Set where\n\
           \  field c d : Nat\n\
            v : S → Nat\n\
            v s = ?\n")
      in
      equal_string ~expected:"\"u (mk a b) = ?\""
        (split session "0" ~expression:"r");
      equal_string ~expected:"\"v record { c = c ; d = d } = ?\""
        (split session "1" ~expression:"s"));
  it "should split in where blocks and operator definitions" (fun () ->
      let session =
        session
          (nat
         ^ "w2 : Nat → Nat → Nat\n\
            w2 m n = q n\n\
           \  where\n\
           \    q : Nat → Nat\n\
           \    q z = ?\n\
            _+'_ : Nat → Nat → Nat\n\
            n +' m = ?\n")
      in
      equal_string ~expected:"\"q zero = ?\\n    q (suc z) = ?\""
        (split session "0" ~expression:"z");
      equal_string ~expected:"\"zero +' m = ?\\nsuc n +' m = ?\""
        (split session "1" ~expression:"n");
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.caseSplit" "0" ~expression:"m")));
  it "should refuse what it cannot split" (fun () ->
      let session = session (nat ^ "f : (Nat → Nat) → Nat\nf g = ?\n") in
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.caseSplit" "0" ~expression:"g"));
      equal_int ~expected:(-32803)
        (error_code (command session "ag2o.caseSplit" "0" ~expression:"y")))
