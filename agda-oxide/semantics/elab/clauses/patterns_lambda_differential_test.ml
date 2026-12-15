(* Generated pattern lambdas and absurd lambdas in argument positions,
   compared with pinned Agda 2.8.0. *)
let run () =
  Test.describe "pattern lambda differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     missing clause, an absurd pattern at an inhabited type, a right side or
     an arity that does not match, or a call that does not decrease. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let t body = add (Printf.sprintf "t%d : ℕ\nt%d = %s\n" d d body) in
      match pick state 18 with
      | 0 ->
          t
            (Printf.sprintf "app (λ { %s(suc n) → n }) %d"
               (pick2 "zero → 1 ; " "") (pick state 3))
      | 1 -> t (Printf.sprintf "%s (λ ())" (pick2 "useEmpty" "useNat"))
      | 2 -> t (Printf.sprintf "useFin %s (λ ())" (pick2 "{zero}" "{suc zero}"))
      | 3 ->
          t
            (Printf.sprintf "useNotIn {%s} {1 ∷ []} (λ { (there ()) })"
               (pick2 "0" "1"))
      | 4 ->
          t
            (Printf.sprintf "app (λ { (a , b) → %s }) (1 , 2)"
               (pick2 "a + b" "a , b"))
      | 5 ->
          t
            (Printf.sprintf "app2 (λ { zero y → y ; (suc x) %s→ x }) %d 3"
               (pick2 "y " "") (pick state 3))
      | 6 ->
          t
            (Printf.sprintf "useVec (λ { %s(cons x _) → x })"
               (pick2 "nil → 0 ; " ""))
      | 7 ->
          t (Printf.sprintf "%s (λ { refl → refl })" (pick2 "useSym" "useSuc"))
      | 8 -> t (Printf.sprintf "%s (λ ())" (pick2 "useOneZero" "useOneOne"))
      | 9 ->
          t
            (Printf.sprintf
               "app (λ { zero → app (λ { %s(suc m) → m }) 1 ; (suc n) → n }) %d"
               (pick2 "zero → 0 ; " "") (pick state 2))
      | 10 ->
          add
            (Printf.sprintf
               "r%d : ℕ → ℕ\n\
                r%d zero = 0\n\
                r%d (suc n) = app (λ { zero → r%d n ; (suc m) → r%d %s }) n\n"
               d d d d d (pick2 "n" "(suc n)"))
      | 11 ->
          t
            (Printf.sprintf "app (λ { true → 1 %s}) %s"
               (pick2 "; false → 0 " "")
               (if pick state 2 = 0 then "true" else "false"))
      | 12 ->
          add
            (Printf.sprintf
               "d%d : (n : ℕ) → Vec ℕ n → ℕ\n\
                d%d = λ { zero nil → 0 ; (suc n) %s }\n"
               d d
               (pick2 "(cons x xs) → x" "nil → n"))
      | 13 ->
          t
            (Printf.sprintf "app {Fin %s} (λ { fz → 0 ; (fs ()) }) fz"
               (pick2 "1" "2"))
      | 14 ->
          t
            (Printf.sprintf "app (λ where\n  zero → 0\n  %s) 2"
               (pick2 "(suc n) → n" "(suc zero) → 1"))
      | 15 ->
          t (Printf.sprintf "first (λ { .fst → 1 %s})" (pick2 "; .snd → 2 " ""))
      | 16 ->
          t
            (Printf.sprintf "%s (λ { {()} })"
               (pick2 "useHiddenEmpty" "useHiddenNat"))
      | _ ->
          t
            (Printf.sprintf "useApart (%s ∷ ((λ ()) ∷ nil))"
               (pick2 "(λ { (there ()) })" "(λ ())"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data Fin : ℕ → Set where\n\
      \  fz : {n : ℕ} → Fin (suc n)\n\
      \  fs : {n : ℕ} → Fin n → Fin (suc n)\n\
       data Vec (A : Set) : ℕ → Set where\n\
      \  nil : Vec A zero\n\
      \  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
       data _∈_ (a : ℕ) : List ℕ → Set where\n\
      \  here : {as : List ℕ} → a ∈ (a ∷ as)\n\
      \  there : {b : ℕ} {as : List ℕ} → a ∈ as → a ∈ (b ∷ as)\n\
       data Apart : List ℕ → Set where\n\
      \  nil : Apart []\n\
      \  _∷_ : {a : ℕ} {as : List ℕ} → (a ∈ as → ⊥) → Apart as → Apart (a ∷ as)\n\
       record _×_ (A B : Set) : Set where\n\
      \  constructor _,_\n\
      \  field\n\
      \    fst : A\n\
      \    snd : B\n\
       open _×_\n\
       app : {A B : Set} → (A → B) → A → B\n\
       app f x = f x\n\
       app2 : {A B C : Set} → (A → B → C) → A → B → C\n\
       app2 f x y = f x y\n\
       useEmpty : (⊥ → ℕ) → ℕ\n\
       useEmpty _ = 0\n\
       useNat : (ℕ → ℕ) → ℕ\n\
       useNat f = f 0\n\
       useFin : {n : ℕ} → (Fin n → ℕ) → ℕ\n\
       useFin _ = 0\n\
       useNotIn : {a : ℕ} {as : List ℕ} → (a ∈ as → ⊥) → ℕ\n\
       useNotIn _ = 0\n\
       useVec : ({n : ℕ} → Vec ℕ n → ℕ) → ℕ\n\
       useVec f = f (cons 1 nil)\n\
       useSym : ({x y : ℕ} → x ≡ y → y ≡ x) → ℕ\n\
       useSym _ = 0\n\
       useSuc : ({x y : ℕ} → x ≡ y → suc x ≡ y) → ℕ\n\
       useSuc _ = 0\n\
       useOneZero : (1 ≡ 0 → ⊥) → ℕ\n\
       useOneZero _ = 0\n\
       useOneOne : (1 ≡ 1 → ⊥) → ℕ\n\
       useOneOne _ = 0\n\
       first : ℕ × ℕ → ℕ\n\
       first p = fst p\n\
       useHiddenEmpty : ({_ : ⊥} → ℕ) → ℕ\n\
       useHiddenEmpty _ = 0\n\
       useHiddenNat : ({_ : ℕ} → ℕ) → ℕ\n\
       useHiddenNat _ = 0\n\
       useApart : Apart (0 ∷ 1 ∷ []) → ℕ\n\
       useApart _ = 0\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "L%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
     [A]ccepted or [R]ejected. *)
  let agda =
    "RRARRRRAARAAARAAAARARRARRARAAAARRARARRAAAAAAAARAAAARRRAARAAAARAAARAARRAAAAAAARARARAARAAAARRAAARARARARAARAARRRAARAAARRAAAAAAARRAARAARAAARARAARRARRARRAAARAAAAARAAAARRAARARAAARRRAAARARARAAARAARARRRAAARRRRRAARAAAARARRRARRARAAAARARAAAAAARRAAAARRARRAAARRAAAARARRAARRAARARARAAARAARARAAAARARAAARAARRAARAAAARRRAAARRRARRARARAARAARAAAAAAAARAARARAAAAARRAAAAAARAAARAARARAARAARRAAAARRRARRARRRAARAAAARRRRRARARRARAARRRRRARAARRRARAAAAARRRAAARARRARARRRRAAARAARAAARRAARAARAARARARRRAARAARARARAARRRARARARRRAARARRARAAARAAARRAARRARAAARAARARARRARARRAAAAAAAARAAAARRARRARRARARARRARRARAARAAAARRRRAARARARRRARARRAAAARRRARRRRRRRAAARRRAARRAAARAAAARRAARAARRAAAAAARRARRARAARAARAARAARRRAAARARRRAAAAAAAAAAARRAARRAAARAARAAAAAAAAAARRARARARRRAARRRRARARARARAAARRRAAAAAARRAAAARRARRAAAAAARARRRAARARRARARRRRARAARRRRAARAARARRRARAAARRARAARRRRARARAAARRAAAARRARRAAARARRRARRRAARARAAARARAAARARRAAAARAARARRAARRRRAARRRAARAAAAAAARARAAARARAAARAAARARRARRRRARAARAAARAAARARRAAARARARARAAARRAARARAAAAARARRRRARARARARARARAARRARRRAAARRRRAAARARRARRARRARARAAAARRRRAARRAARRRAAAARAARAAARRAAARRAAAARARARAARRRRAAAAAARRAARAARAAAARARAAAAAAARRRARARARRAARAARAAAARAAAAARAAARRRAAAAARAARARRAAAAAAAAARRRRARRARRRARRAAARRARARRRRARRRRARAAARAAARAAAAAAAAARRAARAAARRRARAARAARRARAAAAAAARAAAAAAAAARAARRAAAARAAARAARRRRRARAAAAAARRAAAARRARARRAAAAARRRARRRAARAAARAARAAAARRAAARAARAAARAARAAAAARRARARAARAAAARRRARRAAARRRRARARAAAAARRAARRARAARRAAAAAARRARAAAARAAAAARAAARAAARRARRAAAAARAAARARAARAARARAAARARRARAAAARRRARRAARRRRRRAAAAARAARRARARARRRAARRARARRRRRRAAAAAAAAAAAAARAARARRAAARARARRRAAARARARARARRRAAARARARRRRAARAAAARARARRRRRRRRRRAAAARARRAARRARRAARAARRAARRRRAARARARAARRARAAAAAAARAAAARRRRAAAARAAAARAAAAAARRAARRARARAAAARRAAAARRARRAARRAARRAAAAARRRRRAAARARRAARRAAARARARARRAARRARAARRARAAAARAAAARRRAAARARRAAARAAAAAARRAAARRRRRRAARAARARARRRAARRAARARARAAARAAARAARRRRRARRARAAARAAAAARAAAARARRAAAARRAAARARARRAARARARAAAAARAAAAAAAARRARAARARAARAARARAAAAAARRAAAARRAARARAAARRRRRARAAAARARAARARAAAAARRARRRRARRARRARARAAARRRRRAARAAARRAAAARAARARAAARAAAAARAAARRAAARAAAAARRAARRARAAARARAAAARRRAARARARAARRRARRRAARAARRARRAAARAAARRARARARAAAARRRAARAAARRRAAARARAAAAARAAAARARAAARAAARRARAAARRARARRAAAAAAAAAAAARAARRRARRRRAARAARRAAAAARRARRARRRRAAAAAARAARAAAAARRRARAARRRAARAARRRAARARAAAAARAARAAAAAARAARRARAAAARAAAARAAAAAARRARARRRAAARRAAARRRARRAARRAARAARARARAARARRAAAAAAARARRAAARRRRRAAAARAARRAAAARAAAAARAARRARRAAARAARAAAAAAAAARARRAARARAAAAAARRRRRRRRRARRAARARRARRRRAARRAAARAARARRARAARARARARARARAARAAAAARARRARARRRRRRAAARAAAARAAARRAAARARRAARAARARAARRRRARARARARAAAARRAAAARARRAARARAAARARAARRAARAARAAAAAARARRRRARRRAARAARAAAARRARRARRARARAARRARARAARRAAARAAAAAAAARAARAARAAAARRAAARARARARAARAARAARAAARAAARRARRAARAAAARRAAAAAAARRAARRRAAARRRAAARARRAAAARARARARARRAAARAAAARRAARAARRRAARRARARRAARAAAARARARRAARRRAARAARAARRARRRRRAARRAAARRRAAARRARRAAAAARAARRRRARRRRRRRARRRAAAARAARARARRRAARARRRAARAARRRARARARAARRRRAAAAAARRAAARARRARRAARARAAARRRRAAARARRAAAARAAAAAARRAAAARRRARARRAARARAAAARAARRAARAARARRARRRRARRRARRARARARRRARRARARRRAAARAAAAAAAAARAAARRARAARAAARRRAAARRAARAAARAAARRAARAARARRAAAAARRARAARARRARARRAAAARAAARRARAAARRARAAARAARRARARAARAAAAAAAAAARR"
  in
  match Sys.getenv_opt "AGX_PATTERN_LAMBDA_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_PATTERN_LAMBDA_SEED") in
          let count = int_of_string (Sys.getenv "AGX_PATTERN_LAMBDA_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None ->
      it "should decide generated pattern lambdas as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"d4fdc4be0d2e101223bab640fc8ee546"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "L%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
