let run () =
  Test.describe "with and copattern differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* A clause is dropped one time in six, which leaves a case missing. *)
  let keep state = pick state 6 <> 0 in
  let number state vars =
    match pick state 4 with
    | 0 -> "zero"
    | 1 -> "(suc zero)"
    | _ -> (
        match vars with
        | [] -> "zero"
        | _ -> List.nth vars (pick state (List.length vars)))
  in
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    let clause state line = if keep state then add line in
    for d = 0 to pick state 2 do
      match pick state 9 with
      | 0 ->
          (* with on a Boolean, then on a number in one branch. *)
          add (Printf.sprintf "w%d : ℕ → Bool → ℕ\n" d);
          add (Printf.sprintf "w%d n b with b\n" d);
          clause state
            (Printf.sprintf "... | true = %s\n" (number state [ "n" ]));
          if pick state 2 = 0 then (
            add "... | false with n\n";
            clause state
              (Printf.sprintf "...   | zero = %s\n" (number state [ "n" ]));
            clause state
              (Printf.sprintf "...   | suc m = %s\n"
                 (number state [ "m"; "n" ])))
          else
            clause state
              (Printf.sprintf "... | false = %s\n" (number state [ "n" ]))
      | 1 ->
          (* with on two values at once. *)
          add (Printf.sprintf "w%d : Bool → ℕ → ℕ\n" d);
          add (Printf.sprintf "w%d b n with b | isZero n\n" d);
          let pairs =
            [|
              ("true", "true");
              ("true", "false");
              ("false", "true");
              ("false", "false");
            |]
          in
          for i = 0 to 3 do
            let p, q = pairs.(i) in
            clause state
              (Printf.sprintf "... | %s | %s = %s\n" p q (number state [ "n" ]))
          done
      | 2 ->
          (* with ... in, using the equation in one branch. *)
          add (Printf.sprintf "w%d : (n : ℕ) → ℕ\n" d);
          add (Printf.sprintf "w%d n with isZero n in eq\n" d);
          clause state
            (if pick state 2 = 0 then "... | true = zero\n"
             else "... | true = zero-pos n eq\n");
          clause state "... | false = n\n"
      | 3 ->
          (* with abstracts the scrutinee in the goal. *)
          add (Printf.sprintf "w%d : (b : Bool) → not (not b) ≡ b\n" d);
          add
            (Printf.sprintf "w%d b with %s\n" d
               (if pick state 4 = 0 then "not b" else "b"));
          clause state "... | true = refl\n";
          clause state "... | false = refl\n"
      | 4 ->
          (* rewrite by a lemma proved by induction. *)
          add
            (Printf.sprintf
               "w%d : (n : ℕ) → Vec ℕ (n + zero) → Vec ℕ n\n\
                w%d n v rewrite %s = v\n"
               d d
               (if pick state 4 = 0 then "+zero (suc n)" else "+zero n"))
      | 5 ->
          (* with below a constructor pattern of an indexed family. *)
          add (Printf.sprintf "w%d : {n : ℕ} → Vec ℕ n → ℕ\n" d);
          clause state (Printf.sprintf "w%d nil = zero\n" d);
          add (Printf.sprintf "w%d (cons x xs) with isZero x\n" d);
          clause state
            (Printf.sprintf "... | true = %s\n" (number state [ "x" ]));
          clause state (Printf.sprintf "... | false = w%d xs\n" d)
      | 6 ->
          (* A stream by copatterns, sometimes deep ones. *)
          add (Printf.sprintf "s%d : ℕ → Stream\n" d);
          if pick state 2 = 0 then (
            clause state
              (Printf.sprintf "hd (s%d n) = %s\n" d (number state [ "n" ]));
            clause state (Printf.sprintf "tl (s%d n) = s%d (suc n)\n" d d))
          else (
            clause state
              (Printf.sprintf "hd (s%d n) = %s\n" d (number state [ "n" ]));
            clause state
              (Printf.sprintf "hd (tl (s%d n)) = %s\n" d (number state [ "n" ]));
            clause state (Printf.sprintf "tl (tl (s%d n)) = s%d n\n" d d))
      | 7 ->
          (* Copatterns with a split under one projection, or with. *)
          add (Printf.sprintf "p%d : ℕ → Pair\n" d);
          if pick state 2 = 0 then (
            clause state (Printf.sprintf "fst (p%d zero) = zero\n" d);
            clause state (Printf.sprintf "fst (p%d (suc n)) = n\n" d))
          else (
            add (Printf.sprintf "fst (p%d n) with isZero n\n" d);
            clause state "... | true = zero\n";
            clause state
              (Printf.sprintf "... | false = %s\n" (number state [ "n" ])));
          clause state
            (Printf.sprintf "snd (p%d n) = %s\n" d (number state [ "n" ]))
      | _ ->
          (* A copattern lambda. *)
          add (Printf.sprintf "c%d : ℕ → Pair\nc%d n = λ where\n" d d);
          clause state (Printf.sprintf "  .fst → %s\n" (number state [ "n" ]));
          clause state (Printf.sprintf "  .snd → %s\n" (number state [ "n" ]))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data Vec (A : Set) : ℕ → Set where\n\
      \  nil : Vec A zero\n\
      \  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
       record Stream : Set where\n\
      \  coinductive\n\
      \  field\n\
      \    hd : ℕ\n\
      \    tl : Stream\n\
       open Stream\n\
       record Pair : Set where\n\
      \  field\n\
      \    fst snd : ℕ\n\
       open Pair\n\
       not : Bool → Bool\n\
       not true = false\n\
       not false = true\n\
       isZero : ℕ → Bool\n\
       isZero zero = true\n\
       isZero (suc _) = false\n\
       zero-pos : (n : ℕ) → isZero n ≡ true → ℕ\n\
       zero-pos zero _ = zero\n\
       +zero : (n : ℕ) → n + zero ≡ n\n\
       +zero zero = refl\n\
       +zero (suc n) with n + zero | +zero n\n\
       ... | _ | refl = refl\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "W%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. Most rejections are CoverageIssue; the others
     are TerminationIssue, UnequalTerms, MissingWithClauses, ParseError, and
     MissingDefinitions. agx agrees on every case. *)
  let agda =
    "ARRRRARAARRARAAARRRARRRAARRRRRARAARAARRRRRRAARAAAAARAAAAARRARRRRRRRRRRAARRAARRRRRRRRAARRARRRRRRRRRRAARARAARAARARRARRRRAAARAAARRRRRARRAARRRRRARRRAARAARRRARRRAAAARRARRRRARRRRAAAARARRAARRRAARARARRARRAAAARAAARRAARARAAARRRRRRRRAAAARARRRARRRRRARRRRARRARAARARARAARAAARRAAARRARRRRAARAARARARRARRAAARARARRRARAARRARRRRAARAAARRRARRRAARRRARRAAAARAARRARARAAARARAAAAAAAARARRAARRAARARRRRAAAARRRRRRAAAAAAARARAAARRRRAARARRARRARRRRRRRARRARRAAAARAARAAARARRAAARRARRRRAAARRAAAAAAAAARRRRARARRRARARRRAARRAARARRRRRRARARARRRRAAAARARARRRARRRRARRRARRRARRRRARAAARRRAARRRARRARRRRRAAAAAARARRRRRRRRAAARAARRRRRRAAARAAARARRRAARRRRAARAAAARRRRAARRARAAAARRRRRRRAARRRAAAAARARARRAARRRRRARARARRRRRRARAAAARRRAARRRARARRAARRARRRRRRRRRRRARRAARRRRRARRAARAAAARAARRARARRRRRRAARRRRRRARRARRRRAARRRAAARRAAAARARARARAAAARARARRAAAARARARRRRRRARRAARRRRAAARRARRRRAARRARARAAARRRRRRARRRRRRARRRARARRRARRRARARRAAAARRRRARRAARRRRAAAAARAARARRRRRAARRAAAAARRARRARRRRRRRAAAARAARRRRRRRRAARRARARARRARRARRRARRARRARRRARARAAARARRARRRRARRRAAARRAARAAAAAARRRRRAAAAARRAARRRARRAARRRRRARRRARAAAAAARRARAAARRARAAARRRRARRRRRRARAARRRRARARRRRARRRARRRARRRRRAARRARRARARRAARRRRRRRRARAARRRRRRAAAAAAAARRAARAARARRRRRARARAARAAARRAAAARAARRRARRRRRRAARARRRARRAAARRRAAAARRARARAARRAARARRRRRRRRAAARRAARARARAARRAARAAAARRAARARARAAAAAARRARARARRAARRRRRAARRRARRRRRAARAARRRAARARRRRRARRARRAARARRARRARARRARAAARARAARAARRRRAAARRAARARRARRRAARRRRRRAAARRRARARAAARAARRRARAAAAAAAARARRRRAARRARRARRRARRRRARARAARARAARRARRRARRARRRRARAARRARAARRRARARAARRRAARRRRRRARRARARARRRRRARRRARRRRRARAARARRRAARRRRRRARRARRRRRARAAAAARARRRRAARAARAARRRRRARRARRRAAARRAARARAAARARRRRRARRARRRARRRRRARARRRRRRARRRRRRRAARARRRARRAAARRRAARRARRRRARRARARARRRARRARARARARRRAARAAAAAAAAAARRRRRRRRARRRRRRRRRAARARAARRRRRRARRRAAARRRARARRARAARRARRAARRAARRRRRRRARRARRRAARARARAARARRRARRRARRAAAAARRAARARRRARARARAARRAARRRRRRARRARAARAARRAARRARARRRRRRRRAARRAAAARAAAARRRRAARRRARAAAARRRRRAARAARRRRAARRARRRARRRARRAAARRRARRRRARRARAARRARRARRARRRARRRRRAAARRRAARRAARRARARAARARRRRARRRRRRARRAARARAARARARRRRRARARRAAARAARRAAARRARRAARARRARARAAARARAARARARAARARRARAARRARAARRAAARARRARRAAARRARRAAAAAARRRRAARRRARRRRARRRRRAAARRRAARRARARRAARRRARARAARRRRRARRRAARRARAAAARARAAAAAARARRAAAAARAARRARRARRAAAAARARRRRRARRAARRARRAARRRRARAARRRRRRAAARARARAAAAAARRARRRRAAARRAAARRRARAAARARRARARAARAAAARRARRARARRRARRAARARARRAAAARAARAAAARRRRAARRRRRAAAARAARARRRRAARRRARRRRRARRRARARRARARRAARRRRRRARRRRRARRRRRRARRARARRRRAARRRRARRAAAAARRRRAAAAARARARAARRRRRRRAAARARRRRRRARARRARRRRRARRRARAARRRAARRRRRRRARRRRAAARAARRARRARRRAARRARAARRAAAARRRAARARRARRRARRRRRRRRARRRRRARAAARRAAAAAARRRARRRRAARARARRRAAAAARRRRRRRARRARRRRRAARAAAARRRRARRAAARAARARARARRRRRARRRRRAARRARRRARRAARARRAARRRAAARAAARRRRRRRRARARRARRARRARRRARRRARAARRRAAARRAARRAAAAAARRARRARRAAARAARRARAAAARARRRRRRAARRRRARARARRRRRRAARARARRARRRRRAARRRRRRARARARRARRRARRAARAAAAARRARRRRRAAARRRARAARARRRRARAARRRAARRARAARRRARRRRAAARAAAARRRRRRRARARARRRARARAARAAARRRARRRRRARARRRAAAAAARRRRRARRRRRAAARAAARRRRRARRAARAAAARRRRRARRRRRAARRRARARARARARRARRARRARAAARAAARAARRRRAAAARRARARRARAARAARRRARRRRRARARRARRRARRRRRARRRARRRRARRRARARRARAARRRRRAARRARAAARRAARAAARRRARRAA"
  in
  it
    "should decide generated with and copattern definitions as pinned Agda does"
    (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"9d9fef92d31557951157b7d78b00b245"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "W%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_WITH_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_WITH_SEED") in
          let count = int_of_string (Sys.getenv "AGX_WITH_COUNT") in
          List.iter
            (fun (name, body) ->
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel (source name body);
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases seed count))
  | None -> ()
