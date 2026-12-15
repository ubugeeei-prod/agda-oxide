(* Generated macros, unquote, unquoteDecl, and unquoteDef, compared with
   pinned Agda 2.8.0. *)
let run () =
  Test.describe "reflection differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: an
     equation the computation does not meet, a solution of the wrong type,
     a macro argument of the wrong type, or a failing computation. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let t ?(type_ = "ℕ") body =
        add (Printf.sprintf "t%d : %s\nt%d = %s\n" d type_ d body)
      in
      let p left right =
        add (Printf.sprintf "p%d : %s ≡ %s\np%d = refl\n" d left right d)
      in
      let td = Printf.sprintf "t%d" d in
      match pick state 18 with
      | 0 -> t ~type_:(pick2 "ℕ" "Bool") "zeroM"
      | 1 ->
          t "sucM 4";
          p td (pick2 "5" "4")
      | 2 -> t (Printf.sprintf "constM %s" (pick2 "3" "true"))
      | 3 ->
          t "catchM";
          p td (pick2 "7" "0")
      | 4 -> t (pick2 "zeroM" "failM")
      | 5 ->
          t "normM (2 + 3)";
          p td (pick2 "5" "6")
      | 6 ->
          t
            (Printf.sprintf "unquote (λ h → unify h (lit (%s)))"
               (pick2 "nat 2" "string \"x\""))
      | 7 ->
          add
            (Printf.sprintf
               "unquoteDecl dd%d = bindTC (declareDef (vArg dd%d) (def (quote \
                ℕ) [])) (λ _ → defineFun dd%d (clause [] [] (lit (nat 4)) ∷ \
                []))\n"
               d d d);
          p (Printf.sprintf "dd%d" d) (pick2 "4" "5")
      | 8 ->
          add
            (Printf.sprintf
               "f%d : ℕ → ℕ\n\
                unquoteDef f%d = defineFun f%d (clause ((\"x\" , vArg (def \
                (quote ℕ) [])) ∷ []) (vArg (var 0) ∷ []) %s ∷ [])\n"
               d d d
               (pick2 "(var 0 [])" "(lit (string \"s\"))"));
          p (Printf.sprintf "f%d 3" d) "3"
      | 9 ->
          t ~type_:"{A : Set} → A → A"
            (Printf.sprintf "idM (λ x → %s)" (pick2 "x" "0"))
      | 10 ->
          t ~type_:"ℕ → ℕ" "lamM";
          p (td ^ " 4") (pick2 "4" "5")
      | 11 ->
          p "quoteTerm (suc zero)"
            (pick2 "con (quote suc) (vArg (con (quote zero) []) ∷ [])"
               "lit (nat 1)")
      | 12 -> p "quoteTerm 2" (pick2 "lit (nat 2)" "lit (nat 3)")
      | 13 ->
          t "idM suc 3";
          p td (pick2 "4" "3")
      | 14 -> t ~type_:(pick2 "ℕ" "Bool") "typeM"
      | 15 ->
          add
            (Printf.sprintf
               "g%d : Set → {B : Set} → B → Set\n\
                g%d = unquote (λ h → unify h (lam visible (abs \"S\" (lam \
                visible (abs \"b\" (var 1 []))))))\n"
               d d);
          p (Printf.sprintf "g%d ℕ {Bool} true" d) (pick2 "ℕ" "Bool")
      | 16 ->
          t "reduceM (2 * 3)";
          p td (pick2 "6" "5")
      | _ ->
          t
            (Printf.sprintf
               "unquote (λ h → unify h (%s (quote suc) (vArg (lit (nat 1)) ∷ \
                [])))"
               (pick2 "con" "def"));
          p td "2"
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "open import Agda.Builtin.Unit\n\
       open import Agda.Builtin.String\n\
       open import Agda.Builtin.Sigma\n\
       open import Agda.Builtin.Reflection\n\
       pattern vArg x = arg (arg-info visible (modality relevant quantity-ω)) x\n\
       macro\n\
      \  zeroM : Term → TC ⊤\n\
      \  zeroM h = unify h (lit (nat 0))\n\
      \  idM : Term → Term → TC ⊤\n\
      \  idM t h = unify h t\n\
      \  sucM : Term → Term → TC ⊤\n\
      \  sucM t h = unify h (con (quote suc) (vArg t ∷ []))\n\
      \  constM : ℕ → Term → TC ⊤\n\
      \  constM n h = unify h (lit (nat n))\n\
      \  failM : Term → TC ⊤\n\
      \  failM h = typeError (strErr \"no\" ∷ [])\n\
      \  catchM : Term → TC ⊤\n\
      \  catchM h = catchTC (unify h (lit (string \"s\"))) (unify h (lit (nat \
       7)))\n\
      \  normM : Term → Term → TC ⊤\n\
      \  normM t h = bindTC (normalise t) (λ v → unify h v)\n\
      \  reduceM : Term → Term → TC ⊤\n\
      \  reduceM t h = bindTC (reduce t) (λ v → unify h v)\n\
      \  lamM : Term → TC ⊤\n\
      \  lamM h = unify h (lam visible (abs \"x\" (var 0 [])))\n\
      \  typeM : Term → TC ⊤\n\
      \  typeM h = bindTC (inferType h) (λ A → bindTC (checkType (lit (nat 1)) \
       A) (λ v → unify h v))\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "Q%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_REFLECTION_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_REFLECTION_SEED") in
          let count = int_of_string (Sys.getenv "AGX_REFLECTION_COUNT") in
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
      (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 1, in order:
         [A]ccepted or [R]ejected. agx agrees on every case. *)
      let agda =
        "RRRRRAARAARARAAARARARRRARRRARRRAAARRARRRRAAAAAARRRARAARRRRRARAAARRARARRRARRRAARARARRARRRRRRRRARRAAAAARRRARARAARAARRARRARAAAARAAAAAAAARARRAAARAAARAARAAARAARAAAAAAARRAAAARRRRAARAARAAAAARARAARRRRARAAAAAAAARARARRRRRRRRAAAAAAAARAARRRRARARRRARRRAARRRARAAAAARRAAAARARAAAAARRRRAARRARRRAARAAAARAAAARARRRRAAARRAARAARARARARARAAARRRRRARRARARARAAARARRRAAAAAAARAAAAAAARRARRRARRRRARARARAAAARAAAARAARARAARARAAAARRRAARRAARRARARARRAARAARRRRRRRAARRARAAARRRRRAARAARRRAAAARARARAARRRARARRARRRRARRARRAARRRARRARRRRARARRARAARAAAAAARRRRAAARAARRRRARARARRRAARARRARRAAARAARARARARRAAAAARRARAARRRRAAAAARRARAAARRRRAARRARAAARARARARAAAAAARRAAARARAAAARAAAAAARRRRRARARRRAARARARRRRRAARAARRRRRAARRARRARAARRRARRRAAARAAAAAARRRRARRRAARRAARRAARRAARAARARAARRRRRRARRAAAARARRRRAARRAAARRRARRARRRRRAAARRAAARAAAAARARRAAARAARRARRRAAAAAARAARRAAAAARARARARARAARRARARAAAARRAAARAAAAAARARARARRRRRRRAARAAAAAAAAAARARAARRRARRAARRRARAAAARRRAARRRAARRRRRARRARRRARRARRRRARAAAAARRAARAARARARRARRAAARRRRARRRARRRRARRAAAARRARRRAARRAARAAARAAAAAARRRRRRRAAAARRARRAAARAARAAAARRAARRAAARARRARRARRAAAAARARRRRRARAARARRARAAARAAARRRARRRARRRRARARRRRARRARARARRRRRRAARARARAARAAAARAAARARARRARAAAARRAAAAARRAARARRRRAAAAARARARRARRARAAARAAAARRARARRRRAAAAAARARRARRRRAAARRAARARRRAARARAARAAAARRARARRARRAARARRARARRRARRARARARRAAARRAAAAARAAARARRRARAARARARRRARAAAARRRARRAAARRAARAARRAARRRRARAARARRRAAAAAARAAARAAARRAAARRAAAARAARAAARRRARARRARAARAARAARRARARAAARAAARAAARARRRRRRAAARAAAAAARRAAAAAAARARARRRRAAAAAAARRRAAARAAAAARARRRRAAARRRRARARARAAAAAAAARRARARRARARRARRARARAAAARAAAARARRRRRRARRARARARRARRRRARAAARRAARARAARRRAAARRAAAAAARRARARAAARRARRRRRAAARAAAARRRAARRRRAARARRARRARAARARAARAAARAAAAAARAARAARARAARARAARARAARARRARARARRRAAAAAAARARAAARRARRARRRAARARRARAAARRRRARRRAARRRRRRRRARRARARARARRRRARAARARAAAARRRRRRARARRARAARRAAARRRAARARRAAAAARRRRARRRAARARRRRAAAARRAAAAAARARRARRRAAAARARRAARARAARARRRAARARAARARRAARAAAARRARRRARARARARAAAARRRRARRRARAARAAARARARARARRRRAARAAARRRRRAARRRRARAARRARRRRARRRRAARRAAAARAAARAARRRAARRARARARRARAAAARAAAAAARARRRRAAAARAAAARRAAARARAARAARRARRARRAAAAARAAAAAAAARARRRAARARRARRARAARRRAAARAAAARAARRRARARAAAAARARAARAARAAAARARAARAAAAAAARRARARRRRRARAARRARARAAARAAARARRRARAAARRARRRRRARRRRAARRARAAAAARRRAAARRRAARAAAARAARAAAAARRRAAARARAAAAAAAAARAAAAAAAARRARAAAAAARRRARRARRAARRAAARRARARRAARAARAARAARARRRRRRRRRAAAAARAAAAAAAAARAARAAARARARRAARAAARRRRARRRAAAAAAARRAARRRARAARRAARAARAAARAAARARRRARRRARRARRRAARRRAARARAARRRRRARRAARAARAAAAARARARAAARAAARARRAAARAARAAAAARAAARAARRAAAARRARRRAAAAARAARARAAARARAAARAARRAARRARRRRAARRAARAARRARARRAAARAARRAAAARRARARRAAAARRRAARRRARRRAAARAARRARRRRRAARRARARAARRAAARRRARRRRAAAAAAARRRRRRRRRAAAAARARARARRARRARARARRARAARARAAAARARAARAAAARARAARARAAAAARRRARARRRRARRRAARAAAARRAAAARAAAARARRAAAAARAARARARRRRRARAARAAARARARRRARRARRRARRRAAARAAAARRAARAAARRAARRRRRRRARRAAARRRAARAAAAARAARRARRRRRRAAAARRARARAAARARARRRARARRRRARAAAARAARAAAARRAARAAARAAARARARRARRARAAAAARRRARARARAAAARRRRAAAARRRAARRRAAARAARRAARARRAAAARRRRARARAARAAAARAAARARRRARRRAAAARARRARAARAARARAAAARARRRRRARARRAARAAARARRRRAARRRARARRRRAAARARARARRAARRAAARRARAARRRAARRAARAAAARRRAARAAARRAARAARRRARRARAAAARRAARRARARAR"
      in
      it "should run generated macros and unquoting as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"a1968e58cc1c3c42bd5fb18a8c3473ee"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "Q%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
