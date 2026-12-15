(* Generated uses of irrelevant variables and of Prop, compared with pinned
   Agda 2.8.0. *)
let run () =
  Test.describe "irrelevance differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  (* Parameter kinds: a relevant or irrelevant number or Boolean, a proof of
     the Prop [P], a squashed number, or a proof of the empty Prop [Q]. *)
  let binder kind name =
    match kind with
    | `N -> "(" ^ name ^ " : ℕ)"
    | `IN -> ".(" ^ name ^ " : ℕ)"
    | `B -> "(" ^ name ^ " : Bool)"
    | `IB -> ".(" ^ name ^ " : Bool)"
    | `P -> "(" ^ name ^ " : P)"
    | `S -> "(" ^ name ^ " : Sq ℕ)"
    | `Q -> "(" ^ name ^ " : Q)"
  in
  (* Functions whose parameters have random kinds, with bodies that use the
     parameters in relevant and irrelevant positions, sometimes wrongly; a
     quarter split on their first parameter. Then a few fixed equations,
     some of which hold only by irrelevance. *)
  let generate state =
    let functions = 1 + pick state 3 in
    let kinds =
      Array.init functions (fun _ ->
          Array.init
            (1 + pick state 3)
            (fun _ -> choose state [ `N; `N; `IN; `IN; `B; `IB; `P; `S; `Q ]))
    in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for f = 0 to functions - 1 do
      let ks = kinds.(f) in
      let arity = Array.length ks in
      let names = Array.init arity (fun i -> Printf.sprintf "x%d" i) in
      let split = pick state 4 = 0 in
      (* Variables in scope by kind; a split may bind a number. *)
      let vars = ref [] in
      for i = 0 to arity - 1 do
        vars := (ks.(i), names.(i)) :: !vars
      done;
      let of_kind wanted =
        List.filter (fun (k, _) -> List.mem k wanted) !vars
      in
      let var wanted fallback =
        match of_kind wanted with
        | [] -> fallback
        | some -> snd (choose state some)
      in
      let mistake () = pick state 8 = 0 in
      let rec number depth =
        match pick state (if depth = 0 then 2 else 5) with
        | 0 -> "zero"
        | 1 -> if mistake () then var [ `IN ] "zero" else var [ `N ] "zero"
        | 2 -> "(suc " ^ number (depth - 1) ^ ")"
        | 3 -> "(k " ^ var [ `N; `IN ] "zero" ^ " " ^ number (depth - 1) ^ ")"
        | _ when f > 0 ->
            let g = pick state f in
            (* A closed proof of the empty Q does not exist. *)
            if Array.mem `Q kinds.(g) && of_kind [ `Q ] = [] then "zero"
            else
              "(f" ^ string_of_int g ^ " "
              ^ String.concat " "
                  (Array.to_list
                     (Array.map
                        (function
                          | `N -> number (depth - 1)
                          | `IN -> var [ `N; `IN ] "zero"
                          | `B ->
                              if mistake () then var [ `IB ] "true"
                              else var [ `B ] "true"
                          | `IB -> var [ `B; `IB ] "false"
                          | `P -> var [ `P ] "p"
                          | `S -> var [ `S ] "(sq zero)"
                          | `Q -> var [ `Q ] "q")
                        kinds.(g)))
              ^ ")"
        | _ -> var [ `N ] "zero"
      in
      add
        (Printf.sprintf "f%d : %s → ℕ\n" f
           (String.concat " → "
              (Array.to_list (Array.mapi (fun i k -> binder k names.(i)) ks))));
      let rest = String.concat " " (List.tl (Array.to_list names)) in
      let clause first =
        add (Printf.sprintf "f%d %s %s = %s\n" f first rest (number 2))
      in
      if split then (
        let first = names.(0) in
        vars := List.filter (fun (_, name) -> name <> first) !vars;
        match ks.(0) with
        | `B | `IB ->
            clause "true";
            clause "false"
        | `N | `IN ->
            clause "zero";
            vars := (`N, "m") :: !vars;
            clause "(suc m)"
        | `P -> clause "p"
        | `S ->
            vars := (`N, "m") :: !vars;
            clause "(sq m)"
        | `Q -> add (Printf.sprintf "f%d () %s\n" f rest))
      else clause names.(0)
    done;
    for e = 0 to pick state 3 - 1 do
      add
        (choose state
           [
             Printf.sprintf "e%d : (g : .ℕ → ℕ) → g 0 ≡ g 1\ne%d g = refl\n" e e;
             Printf.sprintf "e%d : (g : ℕ → ℕ) → g 0 ≡ g 1\ne%d g = refl\n" e e;
             Printf.sprintf "e%d : d 0 1 ≡ d 1 1\ne%d = refl\n" e e;
             Printf.sprintf "e%d : d 0 0 ≡ d 0 1\ne%d = refl\n" e e;
             Printf.sprintf
               "e%d : (F : P → Set) (x y : P) → F x → F y\ne%d F x y z = z\n" e
               e;
             Printf.sprintf
               "e%d : (F : Sq ℕ → Set) → F (sq 0) → F (sq 1)\ne%d F z = z\n" e e;
             Printf.sprintf
               "e%d : (F : Sq ℕ → Set) (x : ℕ) → F (sq x) → F (sq 1)\n\
                e%d F x z = z\n"
               e e;
             Printf.sprintf "e%d : .(n : ℕ) → n ≡ n → ℕ\ne%d n _ = 0\n" e e;
             Printf.sprintf "e%d : Sq ℕ → Set\ne%d (sq _) = ℕ\n" e e;
             Printf.sprintf "e%d : Q → ℕ\ne%d ()\n" e e;
             Printf.sprintf "e%d : .Q → ℕ\ne%d ()\n" e e;
             Printf.sprintf "e%d : .(b : Bool) → ℕ\ne%d b = k b 0\n" e e;
             Printf.sprintf "e%d : (x : P) → Sq ℕ\ne%d p = sq 0\n" e e;
             Printf.sprintf
               "e%d : (h : .ℕ → ℕ) .(n : ℕ) → h n ≡ h 0\ne%d h n = refl\n" e e;
           ])
    done;
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --prop #-}\nmodule " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "data P : Prop where\n\
      \  p : P\n\
       data Q : Prop where\n\
       data Sq (A : Set) : Prop where\n\
      \  sq : A → Sq A\n\
       data D : Set where\n\
      \  d : .ℕ → ℕ → D\n\
       k : .ℕ → ℕ → ℕ\n\
       k _ m = m\n" ^ body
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
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. The rejections are SplitInProp,
     SplitOnIrrelevant, UnequalTerms, and VariableIsIrrelevant, and agx
     agrees on every case. *)
  let agda =
    "RRRRAAAAARAARAAARRARARRAAAARAAARRAARRAARAAARRARARRRRARRAAARARRRAAARAARARARRRAARARARAARRRAARAARRRARRRARRARAARRRARRRRRAAAARRRRAARARRRRRARAAAARARAARRRARARRRARRRAARARRAAAARAAAARRRRRAARRRAARARAAARARARRAAARRRRRAAAAARAAAAAAAARARARAARRRRRAAAAARRAAARARRARRAAARARAARARAAAARRARAAAAAAARRARRRARAAAAARARARAAARARRARRAARRAARRARRRARRARRRARRARRARAAAAARRRAARRRAARRAAARARAARRRAARRAARRARARRRRARRAARAARRRRRRARAAAAARARRAAAARRRRRARRARAAARAAAARAAARRARRAAARRRRARAARAAARRRAARARARARAARAAAAAAAAARAARAAARAAARRRARARAAARAAAARAARARRARARARAARAARRAAAAARRRRARRRRAARRAAAARRRRAAARARARRRAAAAARAAAARRRRRRARAAARRRRRARRRAARARRAAARARRRAAAAARARRAAAARARARRRRRRAARARRRRAAARARRRRRARRARAAARRAAAAAAAARRARAAARRAAARRARRARAARAAARARRARRRRRARRRAAARRARAARAARAAARARRARARRRAARRRRARRARAAARRARRARARRRAARARRRRRRAARRAAAAARRAAAAAAARRAARARAARRRRRRARRRRRRRRRRAARRAAAAAARRAAAARARARAARAARARARRARAARARRAARARRARARRARRRRRRRRAARAARAARARRRAAARRARRRRAARAARARRRAAAAAARARAARARRRAAARRRAARRARAARRRARRARARRAAAAARAAAAARRARARRRAARRRAAAAARRARAAARRRRAAARRAAAARRRAARRRRRAAAARRAAARAARARRARAARARRAARRRAAARRRRRAAAARAARARARAARARARARARARRRRRRRRARAAAARRAAARRAARRRAAAARAAARARRARRRAAAARARAAAARARARAAAARAARAAAARRRRAARRARRRRRRRAAAARRRAARARARARARAARAAAARARARAAAAARARRARRARRRAAAAARRARAAARRRRRAARRRARARAAAARARRRRRRAARAARRRRRARAARARARRRARARRAARARARRARAARRRARARAARARARARRRRARRRRAARRARRARAARRRRRAAARAAARRRAARARRRRARAARRRAAAARRRAARRRAARAAARRAAAAARARARRRAARAARRRAARRRAAARARRARRRRAARRRARRARRRRRARARARARRARRRARRRAAAARAAARAAARARRARARRRAARRRAARRRRRRRRRARRARRAAAAAARARRARRAAARARAARRRAARAAARRARRAARAAARAAAARRARAAAAARAARRAAAAAARRAAAARAARAARRRRRARAARRRARRARAAARRRRRRRARRARRARRRRARRARRRRARAAARARRAARARAARARAARAARAAAAAAARRRRAAAARRAAAARARRRRARARARAAARARAAAAAAARARARRAARARAARARRRRAAARARAARAARAAAARARAARAARAAAAAARRARAARAAARARRARRAARAAAARAAAAARARRARRRAAARARARAAARAARAAARAAAARRRAARRAARARRRRRARRRRRARRRAAAAARRARRRARRRARARARRRARARARARARAAAARRRAAARRRARARARAARAARRRRRRAARARRRRAAAAAARARRAAAAARAAAAAAARARRRAARRAARAAAARRAAAAARAAAAARRAAAARARARRRRRARAARRARAAARAARRARRRARRRRRAARAAAAAARAAAAAARRARRARRARARARAAAARARARRRARRRARRARRARAAAAARAARARAAARARARARRRRAARARRRRRRAAARRARRAAAAAARRARRRAAARARARRRRRAARRRRRAAARAAAAAARAAARARRARARARRRAAAARRAARRAARAARAARARRRARRAAAAARAAARRRRAAARRARARRRRARRRRARARRRRAAARRRRRRAARARAAAARARRAAAARRRRRAARAARARARRRAARARAAAAAARRARAARAAAAAARRRRARAARRRRAARAARRAARAAARARRRARAAARARRRAARRARRARRRRAAAAAARRRAAAARAAAARRAAARRARRAAARAARAAARARRARARRAARRARRARAAAAARARAARARRAARRRRRAARRRARARRRRARRRRRRRRARARRAAAARRARRARARAAAAARARRRRRRRARARARRRARRARRARRAARRARAARAARAARARARRAAAAARRARRRRRRRAAAARRRRAAAARRRRAAAARARRRRARARAARRAAARAAARRARAAAAARAAAARAAAARRAARRAAAAARRARAAARRAARRRAARRRRAARRAAARRAAAAARAAARRAARAAAAARARRARRARARRAAAAAARARRAAAAARAARRRAARRARAAARRARRRRARRAAARAAARRRRRARAARARAARRARARRRARAARARAAARRAARRRARRAARRRRRRARRARRRARRAAAAARAARAARAAARARARRAAAAARRRRRARRRRAAARRRAARAARRRAARAARRRARRRRRARRAAAARAAAARRARARAAAAARRARARAARAARAAAAARAAARRARARARRARAARAARRARAARARRRRARRRRARRRARRRAAAARAARARAAAARRAARARRAARRAAAARRARAAAAAARRARAARAARARAARARRRAAAARRAARRRRARARRAAARARRRRARRARARAARRARRARRRAAAAARRRRAAAAAARARRARRRRRAARRRARRAAARARAARAA"
  in
  it "should decide generated irrelevant uses as pinned Agda does" (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"b659d4a096ad1f4e614a708ef8ee5144"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "I%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_IRRELEVANCE_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_IRRELEVANCE_SEED") in
          let count = int_of_string (Sys.getenv "AGX_IRRELEVANCE_COUNT") in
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
