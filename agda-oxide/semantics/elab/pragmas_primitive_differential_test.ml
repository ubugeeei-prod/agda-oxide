(* Generated equations over the natural-number, character, string, integer,
   and word primitives, compared with pinned Agda 2.8.0. *)
let run () =
  Test.describe "primitives differential" @@ fun it ->
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  (* Characters as Agda literals with their code points. *)
  let characters =
    [
      ("a", 97);
      ("Z", 90);
      ("7", 55);
      (" ", 32);
      ("\\t", 9);
      ("\\n", 10);
      ("λ", 955);
      ("Λ", 923);
      ("é", 233);
      ("ß", 223);
      ("٣", 1635);
      ("\\DEL", 127);
      ("\\160", 160);
      ("f", 102);
      ("G", 71);
      ("'", 39);
      ("\"", 34);
      ("ℕ", 8469);
    ]
  in
  let char (literal, _) =
    if literal = "'" then "'\\''" else "'" ^ literal ^ "'"
  in
  (* A string literal for the given UTF-8 text. *)
  let quote text =
    let buffer = Buffer.create 16 in
    Buffer.add_char buffer '"';
    String.iter
      (function
        | '"' -> Buffer.add_string buffer "\\\""
        | '\\' -> Buffer.add_string buffer "\\\\"
        | '\n' -> Buffer.add_string buffer "\\n"
        | '\t' -> Buffer.add_string buffer "\\t"
        | c -> Buffer.add_char buffer c)
      text;
    Buffer.add_char buffer '"';
    Buffer.contents buffer
  in
  let words = [ ""; "a"; "ab"; "ba"; "λx"; "x\"y"; "\\"; "\n"; "αβγ" ] in
  let rec div_helper k m n j =
    if n = 0 then k
    else if j = 0 then div_helper (k + 1) m (n - 1) m
    else div_helper k m (n - 1) (j - 1)
  in
  let rec mod_helper k m n j =
    if n = 0 then k
    else if j = 0 then mod_helper 0 m (n - 1) m
    else mod_helper (k + 1) m (n - 1) (j - 1)
  in
  let bool b = if b then "true" else "false" in
  (* Each equation is right or, one time in four, has one mistake. Where the
     answer depends on Unicode classification or on how [show] escapes, the
     right-hand side is drawn from the plausible answers. *)
  let generate state =
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    for d = 0 to pick state 4 do
      let wrong = pick state 4 = 0 in
      let pick2 a b = if wrong then b else a in
      let p left right =
        add (Printf.sprintf "p%d : %s ≡ %s\np%d = refl\n" d left right d)
      in
      let number n = string_of_int (pick2 n (n + 1)) in
      match pick state 16 with
      | 0 ->
          let a = pick state 200 and b = pick state 200 in
          let op, value =
            choose state [ ("+", a + b); ("*", a * b); ("-", max 0 (a - b)) ]
          in
          p (Printf.sprintf "%d %s %d" a op b) (number value)
      | 1 ->
          let a = pick state 6 and b = pick state 6 in
          let op, value = choose state [ ("==", a = b); ("<", a < b) ] in
          p (Printf.sprintf "(%d %s %d)" a op b) (bool (value <> wrong))
      | 2 ->
          let k = pick state 4 and m = pick state 5 and n = pick state 30 in
          let j = pick state (m + 1) in
          let name, value =
            choose state
              [
                ("div-helper", div_helper k m n j);
                ("mod-helper", mod_helper k m n j);
              ]
          in
          p (Printf.sprintf "%s %d %d %d %d" name k m n j) (number value)
      | 3 ->
          let c = choose state characters in
          p ("primCharToNat " ^ char c) (number (snd c))
      | 4 ->
          let n =
            choose state
              [
                65;
                955;
                0xD7FF;
                0xD800;
                0xDFFF;
                0xE000;
                0x10FFFF;
                0x110000;
                0x110000 + 66;
                0x220000 + 0xD800;
              ]
          in
          let wrapped = n mod 0x110000 in
          let value =
            if wrapped >= 0xD800 && wrapped <= 0xDFFF then 0xFFFD else wrapped
          in
          p
            (Printf.sprintf "primCharToNat (primNatToChar %d)" n)
            (string_of_int
               (if not wrong then value else if value <> n then n else n + 1))
      | 5 ->
          let predicate =
            choose state
              [
                "primIsLower";
                "primIsDigit";
                "primIsAlpha";
                "primIsSpace";
                "primIsAscii";
                "primIsLatin1";
                "primIsPrint";
                "primIsHexDigit";
              ]
          in
          p
            (Printf.sprintf "%s %s" predicate (char (choose state characters)))
            (bool (pick state 2 = 0))
      | 6 ->
          let c, cases =
            choose state
              [
                ("a", [ "a"; "A" ]);
                ("G", [ "G"; "g" ]);
                ("λ", [ "λ"; "Λ" ]);
                ("Λ", [ "Λ"; "λ" ]);
                ("ß", [ "ß"; "S" ]);
                ("é", [ "é"; "É" ]);
                ("7", [ "7" ]);
              ]
          in
          p
            (Printf.sprintf "%s %s"
               (choose state [ "primToUpper"; "primToLower" ])
               (char (c, 0)))
            (char (choose state cases, 0))
      | 7 ->
          let a = choose state words and b = choose state words in
          p
            (Printf.sprintf "primStringAppend %s %s" (quote a) (quote b))
            (quote (if wrong && a <> b then b ^ a else a ^ b))
      | 8 ->
          let text, list =
            choose state
              [
                ("ab", [ "a"; "b" ]);
                ("λx", [ "λ"; "x" ]);
                ("", []);
                ("a\"", [ "a"; "\"" ]);
              ]
          in
          let list = if wrong then List.rev list @ [ "a" ] else list in
          let list =
            String.concat " ∷ " (List.map (fun c -> char (c, 0)) list @ [ "[]" ])
          in
          if pick state 2 = 0 then p ("primStringToList " ^ quote text) list
          else p ("primStringFromList (" ^ list ^ ")") (quote text)
      | 9 ->
          let n = pick state 1000 in
          p ("primShowNat " ^ string_of_int n) (quote (number n))
      | 10 ->
          let k = pick state 50 in
          if pick state 2 = 0 then
            p
              ("primShowInteger (pos " ^ string_of_int k ^ ")")
              (quote (number k))
          else
            p
              ("primShowInteger (negsuc " ^ string_of_int k ^ ")")
              (quote ("-" ^ string_of_int (pick2 (k + 1) k)))
      | 11 ->
          let a = choose state words and b = choose state words in
          let name =
            choose state [ "primStringEquality"; "primCharEquality" ]
          in
          if name = "primCharEquality" then
            let c = choose state characters and e = choose state characters in
            p
              (Printf.sprintf "primCharEquality %s %s" (char c) (char e))
              (bool (snd c = snd e <> wrong))
          else
            p
              (Printf.sprintf "primStringEquality %s %s" (quote a) (quote b))
              (bool (a = b <> wrong))
      | 12 ->
          (* How [show] escapes is drawn from Haskell's escapes and the text
             unchanged. *)
          let shown, candidates =
            choose state
              [
                ("primShowChar 'a'", [ "'a'"; "a" ]);
                ("primShowChar '\\n'", [ "'\\n'"; "'\n'" ]);
                ("primShowChar '\\''", [ "'\\''"; "'''" ]);
                ("primShowChar 'λ'", [ "'λ'"; "'\\955'" ]);
                ("primShowString \"a\\\"b\"", [ "\"a\\\"b\""; "\"a\"b\"" ]);
                ("primShowString \"λ\"", [ "\"λ\""; "\"\\955\"" ]);
                ("primShowString \"\\\\\"", [ "\"\\\\\""; "\"\\\"" ]);
                ("primShowString \"\\t\"", [ "\"\\t\""; "\"\t\"" ]);
              ]
          in
          p shown (quote (choose state candidates))
      | 13 ->
          let text, value =
            choose state
              [
                ("", "nothing");
                ("ab", "just ('a' , \"b\")");
                ("λ", "just ('λ' , \"\")");
              ]
          in
          p
            ("primStringUncons " ^ quote text)
            (if wrong then if text = "" then "just ('a' , \"\")" else "nothing"
             else value)
      | 14 ->
          let n = pick state 100000 in
          p
            (Printf.sprintf "primWord64ToNat (primWord64FromNat %d)" n)
            (number n)
      | _ ->
          let n = 1 lsl (20 + pick state 20) in
          p
            (Printf.sprintf "%d * 2" n)
            (Printf.sprintf "%d + %d%s" n n (pick2 "" " + 1"))
    done;
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude
    ^ "open import Agda.Builtin.Nat using (_-_; _==_; _<_; div-helper; \
       mod-helper)\n\
       open import Agda.Builtin.Maybe\n\
       open import Agda.Builtin.Sigma\n\
       open import Agda.Builtin.Int\n\
       open import Agda.Builtin.Char\n\
       open import Agda.Builtin.String\n\
       open import Agda.Builtin.Word\n" ^ body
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
  match Sys.getenv_opt "AGX_PRIMITIVES_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_PRIMITIVES_SEED") in
          let count = int_of_string (Sys.getenv "AGX_PRIMITIVES_COUNT") in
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
        "RARRRAARRARAAAARRRRRRRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRARRRRARRRAAARARRRRAARRAARAARARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRRRARAAARRRARAAARRRARRRRAARAAARARRARRAARRAARRARARRARRRRARRRRARAAARARRARARAAAAARARAARRRRRRRRAARARRARRRAARRARRARAARRRAARAAARAAARRRARARRARAARARARRRAARARRRRRRRRAAARAARRRRRAARAARARRRRRRARAARRRRRRARARRRARARRAAAARARARARRAARRAARRRRARAAAARAARRARAAAARARRARRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRRRRRRARRRAAARAARRRAARRAARAARARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRARARAARRRRARRAARRRARRRRAARAAARRRRARRAARRAARRARARRARRRRARRRAARRAARARRARARAAAAARARAARRRRARRRAARAARARRRAARRARRARAAARRAARRAARAAARRRRRARRARAAAARRRRRAARRRRRRRRRRAAARAARRRARAARRAAAARRRRRARAARRRRRRARARRRARARRAAAARARARARRAARRAARRRRARAAAARAARRARAAAARARRRRRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRARRRRARRRAAARAARRRAARRARRRRRARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRRRARAARRRRARRARRRRARARRAARAAARRRRARRARRRAARRARRRRARRRRARRRAAARAARARRARARAAAAARARAARRRRRRRRRARAARARRAAARRARRARAARRRAARAAARAAARRRRRRRRARAAAARARRRAARRRRRRRRRRAAARRARRRRRAARRAAAARRRRRARAARRRRRRARARRRARARRAAAARARRRARRAARRAARRRRARAAAARARRRARAAAAARARARRRAAAARAARRARRAAARRARAAAAARARARRRRRRRRRRRRRRRARRRAAARARRRRAARRARRRARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRARARAARRRRARAAARRRARRRRAARAAARRRRARRAARRAARRARRRRARRRRARRRRAARAARARRARARAAAAARARAARRRRRRRRAARARRARRRAARRARRARAAARRAARAAARAAARRAARARRARAARARARRRAARARRRRRRRRAAARRRRRRARAARAARAARRRRRARAARARRRRARARRRARARRAAAARARRRARRAARRAARRRRARAAAARAARRARAAAAAAARARRRAAAARAARRARRAAAARARAAAAARARARRRRRRRRRRARRRRARRRAAARARRRRAARRAAAAARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRRRARAARRRRARRARRRRARRRRAARAAARARRARRARRRAARRARARRARRRRARRRAARAAARARRARARAAAAARARAARRRRRRRRAARAARARRRAARRARRARAARRRAARAAARAAARRRARRRRARAAAARARRRAARARRRRRRRRAAARRRRRRRRAARRARARRARRRARAARRRRRRARARRRARARRAAAARARARARRAARRAARRRRARAAAARARRRARAAAAAAARRRRRAAAARAARRARRAAAARARAAAAARARARRRRRRRRRRARRRRARRRAAARAARRRAARRAAARARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRRRARAARRRRARAAARRRARRRRAARAAARARRARRARRRAARRARARRARRRRARRRAARRAARARRARARAAAAARARAARRARRRRRRARAARARRRAARRARRARAAARRAARRAARAAARRAARARRARAARARARRRAARRRRRRRRRRAAARAARRRARAARRAAARRRRRRARAARRRRRRARARRRARARRAAAARARRRARRAARRAARRRRARAAAARRRRRARAAAARAARARRRAAAARAARRARRAAAARARRAAAARARARRRRRRARRRRRRRRARRRAAARARRRRAARRAARAARARRRARRRRAAARRRRRARRRARRRRARARAARRAARRRRARARAARRRRARRARRRRARRRRAARAAARARRARRARRRAARRARARRARRRRARRRRAAAAARARRARARAAAAARARAARRARARRRAARAARARRRAARRARRARAARRRAARAAARAAARRAARARRARAAAARRRRRAARARRRRRRRRAAARAARRRRRAARRAAAARRRRRARAARRRRRRARRRRRARARRAAAARARARARRAARRAARRRRARAARARAARRARAAAAARARARRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRARRRRARRRAAARARRRRAARRAARARRARRRARRRRARARRRRRARRRARRRRARARAARRARRRRRRRARAARRRRARAAARRRARRRRAARAAARRRRARRARRRAARRRRRRRARRRRARRRRAAAAARARRARARAAAAARARAARRRRARRRAARAARARRAAARRARRARAARRRAARAAARAAARRRARARRRRAAAARRRRRAARRRRRRRRRRAAARARRRRRRAARRAAARRRRRRARAARARRRRARRRRRARARRAAAARARARARRAARRAARRRRARAAAARARRRARAAAAAARRARRRAAAARAARRARRAAAARARRAAAARARARRRRRRRRRRRRRRRARRRAAARAARRRAARRAAARARARRRARRRRARARRRRRARRRARRRRARRRAARRARRRRRARARAARRRRARRAARRRAARRRAARAAARRRRARRARRRAARRARR"
      in
      it "should reduce generated primitive equations as pinned Agda does"
        (fun () ->
          let cases = cases 1 3000 in
          Test.equal_string ~expected:"8924d9b2615fc0f994675cb46b8feaf8"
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
