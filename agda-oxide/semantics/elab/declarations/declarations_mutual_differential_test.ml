(* Generated mutual blocks with forward declarations, mixing data types,
   records, and functions, compared with pinned Agda 2.8.0. *)
let run () =
  Test.describe "mutual block differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  (* Each template comes right or, one time in four, with one mistake: a
     wrong index or field, a call that does not decrease, a negative
     occurrence, a missing definition or inductive keyword, or a
     definition without its parameters. *)
  let generate state =
    let buffer = Buffer.create 1024 in
    for d = 0 to pick state 3 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let s = string_of_int d in
      let lines list =
        List.iter
          (fun line ->
            Buffer.add_string buffer
              (String.concat s (String.split_on_char (Char.chr 35) line));
            Buffer.add_char buffer '\n')
          list
      in
      match pick state 16 with
      | 0 ->
          lines
            [
              "data Even# : ℕ → Set";
              "data Odd# : ℕ → Set";
              "data Even# where";
              "  ez# : Even# zero";
              "  es# : {n : ℕ} → Odd# n → Even# (suc n)";
              "data Odd# where";
              "  os# : {n : ℕ} → Even# n → Odd# (suc n)";
              "two# : Even# " ^ pick2 "2" "1";
              "two# = es# (os# ez#)";
            ]
      | 1 ->
          lines
            [
              "isEven# : ℕ → Bool";
              "isOdd# : ℕ → Bool";
              "isEven# zero = true";
              "isEven# (suc n) = isOdd# n";
              "isOdd# zero = false";
              "isOdd# (suc n) = isEven# " ^ pick2 "n" "(suc n)";
            ]
      | 2 ->
          lines
            ([
               "record Box# : Set";
               "data Item# : Set where";
               "  leaf# : Item#";
               "  box# : Box# → Item#";
               "record Box# where";
             ]
            @ (if wrong then [] else [ "  inductive" ])
            @ [
                "  constructor mkBox#";
                "  field";
                "    item# : Item#";
                "depth# : Item# → ℕ";
                "depth# leaf# = 0";
                "depth# (box# (mkBox# i)) = suc (depth# i)";
              ])
      | 3 ->
          lines
            ([ "data V# : Set"; "f# : V# → ℕ" ]
            @ (if wrong then [] else [ "data V# where"; "  v# : V#" ])
            @ [ "f# x = 0" ])
      | 4 ->
          lines
            [
              "data Neg# : Set";
              "data Wrap# : Set where";
              "  w# : " ^ pick2 "(ℕ → Neg#)" "(Neg# → ℕ)" ^ " → Wrap#";
              "data Neg# where";
              "  n# : Wrap# → Neg#";
            ]
      | 5 ->
          lines
            [
              "mutual";
              "  data U# : Set where";
              "    nat# : U#";
              "    pi# : (a : U#) → (El# a → U#) → U#";
              "  El# : U# → Set";
              "  El# nat# = ℕ";
              "  El# (pi# a b) = (x : El# a) → El# (b " ^ pick2 "x" "(El# a)"
              ^ ")";
            ]
      | 6 ->
          lines
            [
              "data Par# : ℕ → Set";
              "par# : (n : ℕ) → Par# n";
              "data Par# where";
              "  pz# : Par# zero";
              "  ps# : {n : ℕ} → Par# n → Par# (suc n)";
              "par# zero = pz#";
              "par# (suc n) = ps# (par# " ^ pick2 "n" "(suc n)" ^ ")";
            ]
      | 7 ->
          lines
            [
              "F# : ℕ → Set";
              "g# : F# 0";
              "F# zero = ℕ";
              "F# (suc n) = Bool";
              "g# = " ^ pick2 "5" "true";
            ]
      | 8 ->
          lines
            [
              "record A# : Set";
              "record B# : Set where";
              "  field bA# : ℕ";
              "record A# where";
              "  field aB# : B#";
              "mkA# : A#";
              "mkA# = record { aB# = " ^ pick2 "record { bA# = 1 }" "1" ^ " }";
            ]
      | 9 ->
          lines
            [
              "data Fin2# : ℕ → Set";
              "double# : ℕ → ℕ";
              "double# zero = zero";
              "double# (suc n) = suc (suc (double# n))";
              "data Fin2# where";
              "  f2# : {n : ℕ} → Fin2# (double# (suc n))";
              "x# : Fin2# " ^ pick2 "2" "1";
              "x# = f2#";
            ]
      | 10 ->
          lines
            [
              "data Rose# : Set";
              "data Forest# : Set";
              "data Rose# where";
              "  rose# : ℕ → Forest# → Rose#";
              "data Forest# where";
              "  fnil# : Forest#";
              "  fcons# : Rose# → Forest# → Forest#";
              "count# : Rose# → ℕ";
              "countF# : Forest# → ℕ";
              "count# (rose# _ f) = suc (countF# f)";
              "countF# fnil# = 0";
              "countF# (fcons# r f) = count# " ^ pick2 "r" "(rose# 0 f)"
              ^ " + countF# f";
            ]
      | 11 ->
          lines
            [
              "data L# (A : Set) : Set";
              "data L# " ^ pick2 "A " "" ^ "where";
              "  lnil# : L# A";
              "  lcons# : A → L# A → L# A";
            ]
      | 12 ->
          lines
            ([ "h# : ℕ" ]
            @ if wrong then [ "k# : ℕ"; "k# = 1" ] else [ "h# = 1" ])
      | 13 ->
          lines
            [
              "mutual";
              "  record Pt# : Set where";
              "    inductive";
              "    field";
              "      here# : ℕ";
              "      more# : Ms#";
              "  data Ms# : Set where";
              "    none# : Ms#";
              "    some# : " ^ pick2 "Pt#" "(Pt# → ℕ)" ^ " → Ms#";
            ]
      | 14 ->
          lines
            [
              "data Tm# : Set";
              "eval# : Tm# → ℕ";
              "data Tm# where";
              "  lit# : ℕ → Tm#";
              "  add# : Tm# → Tm# → Tm#";
              "  ev# : (t : Tm#) → eval# t ≡ " ^ pick2 "eval# t" "true"
              ^ " → Tm#";
              "eval# (lit# n) = n";
              "eval# (add# a b) = eval# a + eval# b";
              "eval# (ev# t _) = eval# t";
            ]
      | _ ->
          lines
            [
              "record Stack# : Set";
              "push# : ℕ → Stack# → Stack#";
              "record Stack# where";
              "  inductive";
              "  constructor st#";
              "  field";
              "    top# : ℕ";
              "    rest# : List ℕ";
              "push# n s = st# n (Stack#.top# s ∷ Stack#.rest# s)";
              "pushed# : Stack#.top# (push# 1 (st# 0 [])) ≡ " ^ pick2 "1" "0";
              "pushed# = refl";
            ]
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
    List.init count (fun i -> (Printf.sprintf "B%d" i, generate state))
  in
  match Sys.getenv_opt "AGX_MUTUAL_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_MUTUAL_SEED") in
          let count = int_of_string (Sys.getenv "AGX_MUTUAL_COUNT") in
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
         [A]ccepted or [R]ejected. *)
      let agda =
        "RRRARAARAARARAAARARAARRARRRARRRAAARRARRRRAAAAAARRRARAARRRRRARAAAARARARRAARARAAAARAAAARARARAAAARRAAAAARRRARARAARAARRARRARAAAARAAAAAAAARARRAAARAAARAARAAARAAAAAAAAAARRAAAARARRAARAARAAAAARARAARRRRARAAAAAAAARARARRRARRRRAAAAAAAAAAARRRAARARRRARRRAARRRARAAAAARRAAAARARAAAAAAARRAARRARRRAARAAAARAAAAAARRRRAAARRAAAAARARARARARAAAARRRRAAAARAAAAAAARARRAAAAAAAARAAAAAAAARARRRARRARARARAAAAAARAAAARAARARAARARAAAAARRAARRAAARARARARRAARAARRRRRARAARRARAAARRRRRAARAARRRAAAARARARAARRRARARRARAARAAAARRAAARRARRAARRAAAARAARAARAAAAAARARRAAARAARRARARARARRRAARARRARAAAARAARARARARRAAAAARRARAARRRRAAAAARRARAAARRRAAARRARAAARARARARAAAAAARRAAARARAAAARAAAAAARRRRAARARRAAARARARARRRAARAARRRRRAARRARRARAARRRARRRAAAAAAAAAARRRAAARAAAARAARRAARAAARAARARAARARRRRARRAAAAAAARRAAARRAAARRRARRARRARRAAARRAAARAAAAARARRAAARAARRARRRAAAAAARAARRAAAAARAAARARARAARAARAAAAAAARAAARAAAAAARARARARRRRRRRAARAAAAAAAAAAAARAARRRARRAARRRARAAAAARRAARRRAARRRRRARRARRRARRARRRAAAAAAAARRAARAARARARRAARAAARRRRARRRARRRRAARAAAARAARARAARAAARAAARAAAAAARRRRRRAAAAARAARRAAARAARAAAARRAARAAAARAAAARRARRAAAAARARRRRRARAARAAAARAAAAAAARRRARRRARRRRARARRRRARRARARARARRARAARAAARAARAAAARAAARARAARARAAAARRAAAAARRAAAAARRRAAAAARARARRARRARAAARAAAARRARARARAAAAAAARARRARRRRAAARAAARAARRAAAARAARAAAAARARARAARRAARARRARARRAARRARARARRAAARRAAAAARAAARARRRARAARARARRRARAAAARRRARRAAARRAARAARRAARRARARAARARRRAAAAAARAAARAAAARAAARRAAAAAAARAAARRRARARRARAAAAARAARAARARAAARAAARAAARARRRRRRAAARAAAAAARRAAAAAAARAAARRARAAAAAAARRRAAARAAAAARARRRRAAARRRRARARARAAAAAAAARRARARRARARRARRARARAAAARAAAARARARARAARRARARARRAARARARAAARAAAAARAARRRAAARRAAAAAARAARAAAAAARARRARRAAARAAAARRRAARRRAAARARRARRARAARAAAARAAARAAAAAARAARAARARAARARAARAAAARARRARARARARAAAAAAAAARAAARRARRARRRAARARRAAAAARRRRARRRAARRRAARRRAARARARARARRRRARAARARAAAARRRAARARAARAAAARRAAARARAARAARAAAAAARRRARRRAARARRARAAAARRAAAAAAAARRARRRAAAARARRAARARAARARRRAARARAARAAAAARAAAARAARRAARARARARAAAARRRRARARAAAAAAAARARARARARRRAAAAAAARRRRRAARRRRARAARRARARRARRRRAARRAAAARAAARAAARRAARRARARARRARAAAARAAAAAARAARRRAAAARAAAAARAAARARAARAARRARRARAAAAAARAAAAAAAARARRAAARARRARRARAARRRAAARAAAAAAARRAARARAAAAARARAAAAARAAAARARAARAAAAAAARRARARRRRRARAARRARARAAARAAARARRRAAAAARRARRRRRARRRRAARRARAAAAARRRAAAARRAARAAAARAARAAAAAAARAAARARAAAAAAAAARAAAAAAAARRARAAAAAARRRARRAARAARRAAARRARARRAAAAARAARAARAARRRRRRRRAAAAARAAAAAAAAARAAAAAARARAARAARAAARRRAARRAAAAAAAARRAARRRARAARRAARAARAAARAAARARRRARARARRARRRAARRRAAAARAARRRRAARRAAAAAAAAAAARARAAAAARAAARARRAAARAARAAAAARAAAAAARRAAAARRARRRAAAAAAAARAAAAARARAAAAAAARAAARARRRRAARRAARAAARAAAARAAARAARRAAAARAARARAAAAARARAARRAARRRAAARAARRARRRARAARAARARAARRAAAARAARRRRAAAAAAARARRRRARRAAAAARAAARARRARRARARARRARAARARAAAARARAARAAAARARAARAAAAAAAARRARARRRRARRRAARAAAARRAAAARAAAARARRAAAAARAARARAARRRRARAARAAARAAAARAAARARRAARRRAAARAAAARRAARAAARAAAAARARRRARAAAARRRAARAAAAARAARRARRRARRAAAARRARARAAARARARRRARARRRRARAAAARAARAAAARRAARAAARAAAAAAAARARRARAAAAARRRARARARAAAARRRRAAAARRRAARRRAAARAARAAARARRAAAARARRAAARAARAAAARAAARARRAARRRAAAAAARRARAARAARARAAAARARRRRRARARRAARAAAAAARAAAARRRARARRRRAAARARARARRAARRAAAARARAARRRAARRAARAAAARRRAAAAAARRAARAARRRARRARAAAAARAARRARARAR"
      in
      it "should decide generated mutual blocks as pinned Agda does" (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"d993b6ede596f70c69e6690882d72bc3"
            (Digest.to_hex
               (Digest.string (String.concat "\000" (List.map snd cases))));
          let disagree = ref [] in
          List.iteri
            (fun i (name, body) ->
              let actual = verdict name body in
              if actual <> agda.[i] then
                disagree :=
                  Printf.sprintf "B%d: agx %c, Agda %c\n%s" i actual agda.[i]
                    body
                  :: !disagree)
            cases;
          match List.rev !disagree with
          | [] -> ()
          | first :: _ as all ->
              Test.failf "%d cases disagree; the first:\n%s" (List.length all)
                first)
