(* Generated implicit-argument insertion and named arguments, compared with
   pinned Agda 2.8.0. *)
let run () =
  Test.describe "implicit argument differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     wrong or unknown name, a hidden argument of the wrong type or in the
     wrong place, or one hidden binder too many. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let t ?(type_ = "ℕ") body =
        add (Printf.sprintf "t%d : %s\nt%d = %s\n" d type_ d body)
      in
      match pick state 20 with
      | 0 -> t (Printf.sprintf "id' {%s} 3" (pick2 "ℕ" "Bool"))
      | 1 -> t (Printf.sprintf "const' {B = %s} 1 true" (pick2 "Bool" "ℕ"))
      | 2 -> t (Printf.sprintf "const' {%s = Bool} 1 true" (pick2 "B" "C"))
      | 3 -> t "const' {B = Bool} {A = ℕ} 1 true"
      | 4 ->
          t
            (Printf.sprintf "k3 %s{%s = 2} {c = 1}"
               (if pick state 2 = 0 then "{a = 1} " else "{_} ")
               (pick2 "b" "d"))
      | 5 -> t (Printf.sprintf "useVec (λ {%s} v → k)" (pick2 "n = k" "m = k"))
      | 6 ->
          add
            (Printf.sprintf "g%d : {n : ℕ} → Vec ℕ n → ℕ\ng%d {%s} _ = k\n" d d
               (pick2 "n = k" "m = k"))
      | 7 -> t (pick2 "h 1 {2}" "h {2} 1")
      | 8 -> t ~type_:"{A : Set} → A → A" (pick2 "λ x → x" "λ {A} {B} x → x")
      | 9 ->
          t ~type_:"Vec ℕ 2" (Printf.sprintf "replicate %s 0" (pick2 "_" "3"))
      | 10 ->
          t ~type_:"Vec ℕ 1"
            (Printf.sprintf "cons {_} {%s} 5 nil" (pick2 "0" "1"))
      | 11 ->
          t ~type_:"Vec ℕ 1"
            (Printf.sprintf "cons {%s = 0} 5 nil" (pick2 "n" "m"))
      | 12 -> t (Printf.sprintf "head (cons 1 %s)" (pick2 "nil" "(cons 2 nil)"))
      | 13 -> t (pick2 "useId id'" "useId (λ x → x + 1)")
      | 14 -> t (Printf.sprintf "id' {A = %s} 3" (pick2 "ℕ" "Bool"))
      | 15 ->
          add
            (Printf.sprintf "g%d : {n : ℕ} → ℕ\ng%d %s = 0\n" d d
               (pick2 "{_}" "{_} {_}"))
      | 16 ->
          t
            (Printf.sprintf "(λ {A : Set} (x : A) → x) {%s} 3"
               (pick2 "ℕ" "Bool"))
      | 17 ->
          t ~type_:"{n : ℕ} → Vec ℕ n → ℕ" (pick2 "λ {n} _ → n" "λ _ {n} → n")
      | 18 ->
          t
            (Printf.sprintf "len {n = %s} (cons 1 (cons 2 nil))" (pick2 "2" "1"))
      | _ ->
          t ~type_:"Vec ℕ 2"
            (Printf.sprintf "map' {B = ℕ} suc (cons 1 (cons 2 %s))"
               (pick2 "nil" "(cons 3 nil)"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data Vec (A : Set) : ℕ → Set where\n\
      \  nil : Vec A zero\n\
      \  cons : {n : ℕ} → A → Vec A n → Vec A (suc n)\n\
       id' : {A : Set} → A → A\n\
       id' x = x\n\
       const' : {A B : Set} → A → B → A\n\
       const' a _ = a\n\
       k3 : {a b c : ℕ} → ℕ\n\
       k3 {a} {b} {c} = a + b + c\n\
       useVec : ({n : ℕ} → Vec ℕ n → ℕ) → ℕ\n\
       useVec f = f (cons 1 nil)\n\
       h : ℕ → {n : ℕ} → ℕ\n\
       h x {n} = x + n\n\
       replicate : {A : Set} (n : ℕ) → A → Vec A n\n\
       replicate zero _ = nil\n\
       replicate (suc n) x = cons x (replicate n x)\n\
       head : {A : Set} {n : ℕ} → Vec A (suc n) → A\n\
       head (cons x _) = x\n\
       useId : ({A : Set} → A → A) → ℕ\n\
       useId f = f 3\n\
       len : {A : Set} {n : ℕ} → Vec A n → ℕ\n\
       len {n = n} _ = n\n\
       map' : {A B : Set} {n : ℕ} → (A → B) → Vec A n → Vec B n\n\
       map' f nil = nil\n\
       map' f (cons x xs) = cons (f x) (map' f xs)\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "I%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_IMPLICIT_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_IMPLICIT_SEED") in
          let count = int_of_string (Sys.getenv "AGX_IMPLICIT_COUNT") in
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
        "RRRRRAARAARARAAARARARRARRARARRRARRRRRRRRRARAAAARRRRRAARRRRRARRAARRARRAARARRARRARARRARAARARRRRARARRRARARRRAARRARRARARAARAAAAAAARARAARAARRRRRARARARRRAAARAAARRARAARAARRRARARARARRRAARAARRRRARAARAARARARARRRRAAARARRARRRRARRRARRRARRRARAAARRRARAAAARRRAAARARAAARRRARRRRRRRARRRRARRARRARAAAARARRRRRRARARRRARRARAAAAAAARRRRAAARAAARARAAAAARRRRRAAAAAARRARARRARRRARRRARAAAARAARARAAAARAARAAARAAAARARRRAARRAARRARRRRRARRARRRRRARRRRRRAAARRRRRAARRARAARRRARRRRARAAAAARRRRAAAARRRRRRAAARARARRARRRRRRAARARAARARRRAARRAAARAAARARRARRAAARRAAAARARRRAARAAAARARARARRAAAAARRAAARARRRARARAAARRRAARRRRRRRRRAARARRRAAARRAAAAARAARRRAAARRAAARAARRAARRRRAARARARRRRRAARAARRRARAARRARRRRRRRRARRRAAAAARAAARAAAARRAAARRAARRAARAARRARRARAARRRRRRARRRRAARRARRRAARRAAARRARRARAAAAARRRARRAAAAARARRAARARRRARARRAAAAAARAARRAAAARRRRARAAAAAARRRRAAARRRRAAAARRAARARRARARARRRRRRRAARAAARAAAAARARARRRRARARRRRRARRAARRRAARRRAARRRRRARRARRARRARRRRARAAARARAARARRRRAAAARRAARAAARRRRRARRARRRRAARAAAARAARRRAARARARAARRRARAARRARRRRRARAAARRARAARAAAARAARARRRRRARAARAARARRARRAAARARRRRARRRARAARARRARAAAARRRRARRRRRRAAARRARARAARARRRRRRRAARRARAARAAARAARARAAAAARRRAARARAARARRRRARRRRRRARRRRAAARRRRARRRRAAAAARRRAAARRARARRRAARRAAARARRARRRAAARRAAARRRRAAAARARAAAARRAAARAARRAARARRARRAARAARRRRARARRRAAARRARRRARRRRRRRRAARARAAAAARRRARRRAARRRAARRRRRARRRAARRARARRRAARRAAAARARAAARARRRARARRAARAARRAARRARRRAARAAARRARARAAARARRRARARRRARRAARARAAARARAAARRAARRAARRAARRRAAAAAAARRAARRARRRRRAARAARAARAAAAARARRRRRRAAARRRRARAARARRAARARRAARAARARRRARRARARRRARAARARRARARRRARAARARARRAARARARRAARRRAARAARRRARARRAARARARRAAAAAARARARRARRRARRRAARRARAARAARRRAAARRARRRRAAARRRAARAARRARARRRRARRARRAARAAARAARAAARAAAARRARRRRRRRARRRAARARRARARRRRRRRRRAAARRRARRRRARRARARRARRRRRARARRARARARARRRRARRRRARAARRRRRARAARAARAAARAARRRRRRRAARARAAARAAARRRARARRARRARRRARAARARRAARRAARARRRARAAAARAAAAARAAAARAAARARARRAAAAARRRRRRRRARARAAAAAARARRRARARRRRRARARARRRRRAARARRRAAARRARRRRRAAARAARAAAARARAAARRARRRARRRRRARRARARAAAARAARRARAARRRRARRAAAARRAAAAARRARRAARRAARAARRAAAARAAAAARRARRAAARARRARRARAARRRRRAARARARARRAARRRRAAARRAARRARRRRAARRARARAAAAAAAARRARARRRRRRRRRARRAAARARRRRRRRARAARRRRRRRRARRRRAAAAAARRARAAARAAARARAAARAAAARARRAAARRRARAAARRARAAAAAAAARARAAAAAARRARAAARARRAARRRRRRAAARARAARRRARARRAAAARAAAARAARRRRRRRRAARRRRAARARAARAARARARARARRRARRAARRRRRRRRAAAAAAAARRARRAAARRRRAARARAAARAAARRAARRRARARRRARRRARAAAAARRARARAAARRARRARRARRRRAARRRRAAAARAAARARRARAAARRRAAARARAARRAARRAAAARARRRAAARAAARAARRARAAARAAAAARAAAARRRRARRRRARARRRRAAAARARARAARRAAAAARARARAARARRARARRAARRRARRRRRARRAAARRAARAARARAARRRAARRRAAARARRRARRARRRRRRAARAAARRRAAARARRRRAAARRRRRRRAARARRAARARARARARARARAARAAAAAARAARARARRRRARRRARAARAARARARRAAARARRAARAARAARAAARRRRRRARRARARAAARARRAAARARRRAARRRAARARAARRRARARARRARARRARRRARRARAAAAAAARAAAAARRRRRARARARARRARRARAARRAAARRRARARRRRARAAAARAARAAAARRAARAAAAAAARARRRARAARRAARAARRRARARARRAAARRRARAARRRAARRAAAARAAAAAARARRAARARRRRAAAAARAARAAARRRRARARRAARRARRRRARAARARAAAARRAAAARRRARRAAARRRAAAAAARRAAAARRRARARARRRRARARARARRRARRARARARARRRRRAAAAARARRARRRAARAAARAAAARAARRRARRARRAAARRAARARRARRAARRRRAAARARAAARARAARAAAARARAAARRARRRRARAARRRRARRAARRAARAARRARAAAA"
      in
      it "should insert and name implicit arguments as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"d6e26ababe8ed3b927f398d7c0a9ef9d"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "I%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
