(* Generated opaque, unfolding, and abstract blocks, compared with pinned
   Agda 2.8.0. *)
let run () =
  Test.describe "sealing differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     sealed body used where it does not unfold, an unfolding clause that
     names a transparent alias or is missing, or an equation the bodies do
     not meet. Where pinned Agda's scope of an abstract block is the
     question, both placements are generated. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let n = pick state 5 in
      (* The proof [k] of an equation, inside the block above it or after. *)
      let proof equation =
        add
          (Printf.sprintf "%sk%d : %s\n%sk%d = refl\n" (pick2 "  " "") d
             equation (pick2 "  " "") d)
      in
      match pick state 18 with
      | 0 ->
          add (Printf.sprintf "opaque\n  x%d : ℕ\n  x%d = %d\n" d d n);
          proof (Printf.sprintf "x%d ≡ %d" d n)
      | 1 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
                opaque\n\
                %s  k%d : x%d ≡ %d\n\
               \  k%d = refl\n"
               d d n
               (pick2 (Printf.sprintf "  unfolding x%d\n" d) "")
               d d n d)
      | 2 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
                opaque\n\
               \  unfolding x%d\n\
               \  y%d : ℕ\n\
               \  y%d = x%d + 1\n\
                opaque\n\
                %s  k%d : y%d ≡ %d\n\
               \  k%d = refl\n"
               d d n d d d d
               (if wrong && pick state 2 = 0 then ""
                else Printf.sprintf "  unfolding y%d\n" d)
               d d
               (if wrong then n + 2 else n + 1)
               d)
      | 3 ->
          add (Printf.sprintf "abstract\n  a%d : ℕ\n  a%d = %d\n" d d n);
          proof (Printf.sprintf "a%d ≡ %d" d n)
      | 4 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  data D%d : Set where\n\
               \    c%d : D%d\n\
                %st%d : D%d\n\
                %st%d = c%d\n"
               d d d (pick2 "  " "") d d (pick2 "  " "") d d)
      | 5 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  a%d : ℕ\n\
               \  a%d = %d\n\
                e%d : ℕ\n\
                e%d = suc a%d\n\
                k%d : e%d ≡ %s\n\
                k%d = refl\n"
               d d n d d d d d
               (pick2 (Printf.sprintf "suc a%d" d) (Printf.sprintf "suc %d" n))
               d)
      | 6 ->
          let k = pick state 3 in
          add
            (Printf.sprintf
               "module M%d (n : ℕ) where\n\
               \  opaque\n\
               \    s : ℕ\n\
               \    s = n + %d\n\
                module N%d = M%d %d\n\
                opaque\n\
                %s  k%d : N%d.s ≡ %d\n\
               \  k%d = refl\n"
               d k d d n
               (if wrong && pick state 2 = 0 then ""
                else Printf.sprintf "  unfolding N%d.s\n" d)
               d d
               (if wrong then n + k + 1 else n + k)
               d)
      | 7 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
               \  l%d : x%d ≡ %d\n\
               \  l%d = refl\n\
                k%d : x%d ≡ %d\n\
                k%d = l%d\n"
               d d n d d n d d d
               (pick2 n (n + 1))
               d d)
      | 8 ->
          let k = 1 + pick state 3 in
          add
            (Printf.sprintf
               "opaque\n\
               \  f%d : ℕ → ℕ\n\
               \  f%d m = m * %d\n\
                k%d : f%d 2 ≡ %s\n\
                k%d = refl\n"
               d d k d d
               (pick2 (Printf.sprintf "f%d 2" d) (string_of_int (2 * k)))
               d)
      | 9 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  s%d : ℕ\n\
               \  s%d = %d\n\
                alias%d : ℕ\n\
                alias%d = s%d\n\
                opaque\n\
               \  unfolding %s\n\
               \  k%d : s%d ≡ %d\n\
               \  k%d = refl\n"
               d d n d d d
               (pick2 (Printf.sprintf "s%d" d) (Printf.sprintf "alias%d" d))
               d d n d)
      | 10 ->
          add
            (Printf.sprintf
               "opaque\n  T%d : Set\n  T%d = ℕ\n%st%d : T%d\n%st%d = %d\n" d d
               (pick2 "  " "") d d (pick2 "  " "") d n)
      | 11 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  record U%d : Set where\n\
                %sk%d : (a b : U%d) → a ≡ b\n\
                %sk%d a b = refl\n"
               d (pick2 "  " "") d d (pick2 "  " "") d)
      | 12 ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
                opaque\n\
               \  unfolding x%d\n\
               \  y%d : ℕ\n\
               \  y%d = x%d\n"
               d d n d d d d);
          proof (Printf.sprintf "y%d ≡ %d" d n)
      | 13 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  data D%d : Set where\n\
               \    c%d d%d : D%d\n\
                %sg%d : D%d → ℕ\n\
                %sg%d c%d = 0\n\
                %sg%d d%d = %d\n"
               d d d d (pick2 "  " "") d d (pick2 "  " "") d d (pick2 "  " "") d
               d n)
      | 14 ->
          add
            (Printf.sprintf
               "module A%d where\n  abstract\n    a : ℕ\n    a = %d\n%s" d n
               (if pick state 2 = 0 then
                  Printf.sprintf "  abstract\n    k : a ≡ %d\n    k = refl\n"
                    (pick2 n (n + 1))
                else
                  Printf.sprintf "abstract\n  k%d : A%d.a ≡ %d\n  k%d = refl\n"
                    d d
                    (pick2 n (n + 1))
                    d))
      | 15 ->
          add
            (Printf.sprintf
               "abstract\n\
               \  a%d : ℕ\n\
               \  a%d = %d\n\
                module B%d where\n\
               \  abstract\n\
               \    k : a%d ≡ %d\n\
               \    k = refl\n"
               d d n d d
               (pick2 n (n + 1)))
      | 16 ->
          add
            (Printf.sprintf
               "module A%d where\n\
               \  opaque\n\
               \    x : ℕ\n\
               \    x = %d\n\
                opaque\n\
                %s  k%d : A%d.x ≡ %d\n\
               \  k%d = refl\n"
               d n
               (pick2 (Printf.sprintf "  unfolding A%d.x\n" d) "")
               d d n d)
      | _ ->
          add
            (Printf.sprintf
               "opaque\n\
               \  x%d : ℕ\n\
               \  x%d = %d\n\
               \  y%d : ℕ\n\
               \  y%d = %d\n\
                k%d : x%d ≡ %s\n\
                k%d = refl\n"
               d d n d d n d d
               (pick2 (Printf.sprintf "x%d" d) (Printf.sprintf "y%d" d))
               d)
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "O%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_SEALING_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_SEALING_SEED") in
          let count = int_of_string (Sys.getenv "AGX_SEALING_COUNT") in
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
        "RAARARAAARRARARARRARARRARAAARRRARRAAARRAARARAAAARRARARAAARAAAARRRRARRAAAARAAARRRRRRAAAARRARARRARRRRAARRRARAAAAAARAARARARAARAARRARAAAARARAAARRAARRRAAAARAARRRRARRRARAAARRRRAAARARARAAAAAARRRAAARAARARARARARARAARRARAARRARARAAAAAARAAAAARRAARRRRAARAARAAAARARRRAAARARRAAAAARAAARRAAAAAARRAAARRARRAARAARRRRARARRRRRRRRRRAARARARRAAAAARAAARRAARRARAAARRRRARRRARRAARAAAAAARARRRAAAAAAAARRAAAAAAARAAAAAARARAARRAARAARRRAAAARRAAARRRARRRRRARRARRAARRRRRRARRRRAARRAAAARAARRRAAARAARAARAAAAAARRARRRARAAAAARARARARARAAARRAARAARARAAAARARARRRAAAARAAARAAAARAARRARAARARARAARRAARRARRRARARARAARRAARARARAAARRAARAARRRARRRAARAARAARAAAAARAAAARARRRARRAAARARARRRRRAAAAARAARARAARAARRARARRAARRARAARAAAARRRRRRAARRRRARAAARARRARAAARAAAAARARRRARAAARARRAARRRRRAAAAAAAAARAARARARAARAARAAARAARRAARRAAAAARRRRARRRRAARRARRRRRAARRRARRRARARAARAAAAARAAARARRAARRRARRARRRARARAAARRRARRAARAAAARARAARRRRRRRARRAAARRARAAAARARARRRAARRRRRRAAARRARARAAARAAAAAAARARARRRARAAARARRRRRAARARARRRARRARARRAARARRARRRAAARARRAARAAARRRRAARARRAARARAARRRARARARAARRRRARRRAAAARAAAAARAARAAARAAARRARRRRARRAAARRRAAARRAARRAAAAAAARRRRRRAAAAAARRARAAAAAAAAAAAAARRAARARRRARARAARRARARARAAARRRRARARRRRAARRRRRRRRARRAAARARRRARARRAARARARARAAAAAARRAARAARAAAAAAARARAAARRAAARRAAARARRAARRAAAAARRRAAAAARAARAARARARRAAAAARRRRRRARAAAARARRARRARRAAAARARRARRRARRRRARARAAARARRRAAAAAARRARAAAARARRAAAAAARRRAAAARRAARARARRRAAAAAAAAAARAAAAAARARRRRRRARAARRAARAAARRRARARARRRRRRAARARRAARAARRRRRRRAAARAAARARRAARRRRRRAARAARARAARARRRAARAAAAARAARARAARARAAARAAAARRAAAARAARRRARRRAARAAAARAARAAARRAAAAARRARAARAAARARRAARARRARRAAAARRRARAAAAARAAAAAAARAAAAARRRARRRRARRARARRRRRAAARAAAARRARRARARAAAAAARAARAAAARRAAAARARARRRRARRAAARRAAARRRARRRRRRRRRAAAAARRAARAAAARAAAARRAAARRRAAARAAARRARAARRRAAAAAAAARRRAAARRARARRRRARARARAAAARARRAAARAARARAAARRRRRARRAAAAAAAAAAAAARARRAARAARARRARRAARRARARAARRRAAAAARRAAARAAARAARRRRRRARRAAAARRRRARRAARRAARAARARRARRAARRRRRRARARRAARARAAAARARARRAARAAAAAAAAARAARARAARARARAARAAARRAAAARRAAARRRRARRRARARAAAAARARAARRAAAAAARAARRARAAAAAAARRRARRRRAAAARRAAARRARARRAARRAARARRAAAAARAAARARRARAAAARARRARRARARAAARRRRRAARRRRARAARRAARARARAAAARRRRAARAAAARRAAAAAARAARARRARAAAAAAAAAAAARRRARRRARARRARARRARARARAAARRRRARARARRRRRAAAAAAARAARRRARARARRAAAARRAARARAARAAAARARRAAAAAAAARARRARAAARRRRRRRRARRRAARRARRRAARRARARARRRARRAAAARRRRARRRRAARAARARRRARARRRARRAAARAAARRRARAAAARRARARARARAAARAAAARAAARAARARRARRARRAAARAAARARAARAAAAAAAAARRAAARARARAAARARRAARAARARRARRAAARAAAARRARAARRRRARRARAARARRRAAARAARRRAARRAAAAAARRAARRAARRAARRARAAAAAARAARRRRAARRARAARARARAARARAARARRRARAAAAARARRRRRRAARAAAAAAAAAAARARAARRAARAARRAARRRAARRARAAAARAARRRARRRRARRARAAARARRAARRAAARRRRRARRAARRAAARARRARRRARARAARRAAAAAAARRAAAARRAAAAARRRAAARRRRRAAAAAAAAAAARAARRRAAARRRRARAAARRRRARARRRAAAAAARRRARRARARRAAAARARRARRAARRARARARARARRAARAAARAAARRRARRARRRAAARARARRAARARAAAAAAARAARARAARAARRRRRRAAARAAARAAAAARRRARARRARRRAAAARAARARARAARAAARRARAARRRRRARRRRAARRAAAAAAAAARRAAARRAARAAAARRARRAAAARARRRAARARRARRRAAAARAAARARAAAAAARRRARRRARAARRAARARARARRARAARRRRARRAAAARRRAARRAARRAARRRRRRRARARRAARRAARRRRAAAAARARARRAARARARRRARRAAAAAAARRRRAARRRRAAARRARRARARRRRRAAAAARRRAAARRRAARAAA"
      in
      it "should check generated sealed definitions as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"4c2e2b5f615909ac8c6ed426f5a0818e"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "O%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
