(* Generated records with each eta setting, compared with pinned Agda
   2.8.0. *)
let run () =
  Test.describe "record eta differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  let value = function "ℕ" -> "zero" | "Bool" -> "true" | _ -> "(λ n → n)" in
  (* One record with zero to two fields, some irrelevant, under one of the
     eta settings and record kinds, then one or two uses: eta expansion,
     equality of any two values, matching by the constructor or a record
     pattern, a definition by copatterns, record update, and constructor
     arguments that differ in an irrelevant field. *)
  let generate state =
    let fields = pick state 3 in
    let types =
      Array.init fields (fun _ -> choose state [ "ℕ"; "Bool"; "(ℕ → ℕ)" ])
    in
    let irrelevant = Array.init fields (fun _ -> pick state 5 = 0) in
    let any_irrelevant = Array.exists Fun.id irrelevant in
    let named = pick state 4 <> 0 in
    let directive =
      choose state
        [
          "";
          "";
          "  eta-equality\n";
          "  no-eta-equality\n";
          "  no-eta-equality\n  pattern\n";
          "  pattern\n";
          "  inductive\n";
          "  coinductive\n";
        ]
    in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    add "record R : Set where\n";
    add directive;
    if named then add "  constructor mk\n";
    if fields > 0 then (
      add "  field\n";
      for i = 0 to fields - 1 do
        add
          (Printf.sprintf "    %sf%d : %s\n"
             (if irrelevant.(i) then "." else "")
             i types.(i))
      done);
    add "open R\n";
    let field_list f = String.concat "; " (List.init fields f) in
    let build values =
      if named then
        String.concat " " ("mk" :: List.init fields values) |> fun s ->
        if fields = 0 then "mk" else "(" ^ s ^ ")"
      else
        "record { "
        ^ field_list (fun i -> Printf.sprintf "f%d = %s" i (values i))
        ^ " }"
    in
    let pattern names =
      if named then
        if fields = 0 then "mk"
        else "(" ^ String.concat " " ("mk" :: List.init fields names) ^ ")"
      else
        "record { "
        ^ field_list (fun i -> Printf.sprintf "f%d = %s" i (names i))
        ^ " }"
    in
    let uses = 1 + pick state 2 in
    for u = 0 to uses - 1 do
      match pick state 7 with
      | 0 when not any_irrelevant ->
          add
            (Printf.sprintf "t%d : (x : R) → x ≡ %s\nt%d x = refl\n" u
               (build (fun i -> Printf.sprintf "(f%d x)" i))
               u)
      | 0 | 1 ->
          add (Printf.sprintf "t%d : (x y : R) → x ≡ y\nt%d x y = refl\n" u u)
      | 2 when fields > 0 ->
          let lemma = (not irrelevant.(0)) && pick state 2 = 0 in
          add
            (Printf.sprintf "get%d : R → %s\nget%d %s = a0\n" u types.(0) u
               (pattern (fun i -> if i = 0 then "a0" else "_")));
          if lemma then
            add
              (Printf.sprintf "t%d : (x : R) → get%d x ≡ f0 x\nt%d x = refl\n" u
                 u u)
      | 2 | 3 ->
          add (Printf.sprintf "g%d : ℕ → R\n" u);
          if fields = 0 then
            add (Printf.sprintf "g%d n = %s\n" u (build (fun _ -> "")))
          else
            for i = 0 to fields - 1 do
              add (Printf.sprintf "f%d (g%d n) = %s\n" i u (value types.(i)))
            done;
          if pick state 2 = 0 then
            add
              (Printf.sprintf "t%d : g%d zero ≡ %s\nt%d = refl\n" u u
                 (build (fun i -> value types.(i)))
                 u)
      | 4 when fields > 0 && not irrelevant.(0) ->
          add
            (Printf.sprintf
               "u%d : R → R\n\
                u%d x = record x { f0 = %s }\n\
                t%d : (x : R) → f0 (u%d x) ≡ %s\n\
                t%d x = refl\n"
               u u
               (value types.(0))
               u u
               (value types.(0))
               u);
          if pick state 2 = 0 then
            add
              (Printf.sprintf
                 "s%d : (x : R) → record x { f0 = f0 x } ≡ x\ns%d x = refl\n" u
                 u)
      | 5 when fields > 0 ->
          let last = fields - 1 in
          let binders =
            String.concat " "
              (List.init fields (fun i -> "a" ^ string_of_int i))
          in
          add
            (Printf.sprintf
               "t%d : (%s : ℕ) .(b c : %s) → %s ≡ %s\nt%d %s b c = refl\n" u
               binders types.(last)
               (build (fun i -> if i = last then "b" else value types.(i)))
               (build (fun i -> if i = last then "c" else value types.(i)))
               u binders)
      | _ ->
          add
            (Printf.sprintf "h%d : R → R\nh%d = λ { %s → %s }\n" u u
               (pattern (fun i -> "a" ^ string_of_int i))
               (build (fun i -> "a" ^ string_of_int i)))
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
    List.init count (fun i -> (Printf.sprintf "R%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. The rejections are UnequalTerms,
     VariableIsIrrelevant, SplitOnNonEtaRecord, SplitOnCoinductive,
     ComatchingDisabledForRecord, and ProjectionIsIrrelevant, and agx agrees
     on every case. *)
  let agda =
    "ARAAAARRRRRRAAARAAAARRAARAARRAAAAARARAARARAARRAARRRRRARAAARRRAAARAAARRRRRRRAARRRARAARARRARAARARRAAAARAARARRRRARRRARARRAARAAAARAARARRARARAAAAARAAAAAARRRRRARARRARRRRRARRRRAAARARARAARAAAARRARARRRAAAAARRAARARARAARARARAARRRARRRARAAAAARAAAAARARARAAARAAAARRAARARARRAARRARRRARARRRAARARAAARAAAARAARAAAAAARRRAAARARRARRARRRRAARRRRARRARAAARAARRARRRRRRRRAARRRRRARAAAARRAAARAAAAARARAARRRRRAARRAAARARAARAARRAAAAARAAAARRAAAAAARAARRARRAAARARRRAARAARRRARRRRRRAARRRRAAARARRRARRARRAAARARRARRRRARRARAARARARARARAARARRARARRAARRARARRARRRRRRAARRAARAAARARRAAAAAARRRRRAARARAARAAARAAARRAAARARAARAARRRAAAAAAARARARRARAAARARRRAAARAAAAARRAAARRRARAAARRRAAARAARAAARARARARAARAAARAARARAAARRARAAAAAAARRRARRRRARAARRRARARRARARRRRRAAAARARAAAAARARARAAAARRRAAAAARARRRARRARRARRAAARRAARAAAARARAARARRAARARAAAAAAAAARAARAAAAARRAARRRAAARRAARAAAAAARRRARRRARRRAARARRAARRAAAARRAAARRRRAARARAARRRRRAAARAAAAARARRRRRRAAARAARAAAAAARRAAARAARRRAARRRARRRRARAAARAAARAAAARAARRARARRARRRARARARRRARRAARRRRRRRRAARRRARARAAARRAARRRRRRRAARAARARARAAAAAARAARARRRRARAAAARARAARAAAAAAAAARARRARARRARAARRARRARARRARRRRARARARARAAARRAAAAARRRARAAAARRRRRAARAARAAARRAARAARAARRARRRARRAAAAAARARRRRAARRARARRARARRAAARRRAARARRARARARRRRARAAARRARAARAARARRARAARRRARAARAAARARARRRAAAAARARRRRRAAAAARARARRAAAAARRRRAAAARRARARRRARAARRARARAARRRARRAARRAARARAARAAARRAARRRRRAAAAARAAAARAARRRRRARARAARRARAAARAAAARARRRRAARRARRRRAAAAAAARAAARRRRRAARARARRAARAAAAARRAARAARRARRAARARAAAARARRARAAARARRRAAAARRAARARARRAAAAARARARAAARRAAARARRRRARRAARARAARRRRAAARAARRRAARRRRRAAARRAAARRAAARRRRARAARAARARRRRAAARAAARRARAAAAARRAAARRRRARRRRAARAAARRARRARAAARAARRRARAAARARRAARAAAARRRAAAAARARRARAAAAARRARRRARRRRAAARRAAARARARRARRRARRRRARRAARARAARAARAARAARRRARAAAAARRAAARRARRAARARARARRARRRAARARARRAARAARRAARRRRAAAARAARRARAAARRRARRAAAAARRARARRRRAARRRAAAARARRRRAARARARRRARAARARAARAARRRAAARAAAAAAARRRARARAAAAAARAARARARRRAARRRAAAARARRRRRARRRRARRRARARARRRRARRAARARRRRRAARARRRRARRAAARARARRRARRAAAARRRRAARRARRAARRRRARAARRAAAAAAARAAARRARARRARRRRRRAAARRARRARAAARAARAAARRAARRAARRAARRAAARRRARARRAARRRAAARRRRRAAAARAARRARARRRAARRARARRAAARARAARARAAARRAAAAARRAAAAAARARAAAAAAARAAAARRARRARAARRRARARARRRRRARAAAARRRRRRARRARAAAAAAAAAAAARAAAARAAARRRARARRRRAARRARAARAAAAAAARARRAAAAAAAAAARRRRRAARARAAARARAAAARRRARAAARRARARARRAARAARRAARAARARAAARRARAAAAARRARAAARAARAARRRAAARAAAAARAARARARAARRRAAARRRAARAAARRARRAAAAAAARRARRRAARRAAARRRAARARRAARAAARARAARRARARRARARRAARAAARARAARARAAARRAARAAARARARRRARRAAAARRAARAARARARAARRAAARARARRRAAAARRAARARAARRARAARARRAAAARAAAAAAARAAARAAAARARAARAARARRAARRRRARARAAARRARAARRARRARRAARRAAARARRAARAARAAARAARRRARRRARARARRRRARAAAARRAAARARARRARRRRRRARARRRARRAARRRRAARAAARAAARAAAAARRRRARARRRRRAARARRRRRARRRRRAARRRRAAARAARAAARAAAAARARARRRARRAAAAARARRRAAARAAARRRRRRAARAAAARARARARAAAAARRARRRARRARAARARRAAARAAARAAAARARRRRRRARAAARARAARRRARAAARRARAARARRARAARAARARRRAAARARRRARAAAAARRARRRRRRRRRARRAAAAAARRAAARRARRAARAARRARARARARAAAAARARRARRAAAAARAARRRRRARARAARRAARRRARRRRARRARAAARRRAARRRAARARRARARAARRRRRARARAARRRAARRAARRRAAAAARRARAARRRRAAAAAAAAAARRARAAARARAARRAARRAAARRARARARRRAAAAAAAARRRRRAARARARAAAAARAARAAAAAARAAARRRRRRAAARAARRAAAR"
  in
  it "should decide generated record uses as pinned Agda does" (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"978cd976b6f8aba96b5cad1202b99481"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "R%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_RECORDS_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_RECORDS_SEED") in
          let count = int_of_string (Sys.getenv "AGX_RECORDS_COUNT") in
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
