(* Generated uses of erased variables and definitions compared with pinned
   Agda 2.8.0. *)
let run () =
  Test.describe "erasure differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let choose state list = List.nth list (pick state (List.length list)) in
  (* A record and a data type with an erased field, then one to four
     functions over ℕ whose parameters are erased at random. A function is
     sometimes erased itself. Each body uses variables, erased or not, in
     positions that are erased or not: arguments of the earlier functions,
     the fields of [W] and [R], the index of an equation, and the type of a
     lambda's binder. *)
  let generate state =
    let functions = 1 + pick state 4 in
    let arity = Array.init functions (fun _ -> 1 + pick state 3) in
    let erased_parameter =
      Array.init functions (fun f ->
          Array.init arity.(f) (fun _ -> pick state 3 = 0))
    in
    let erased_definition = Array.init functions (fun _ -> pick state 6 = 0) in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    add
      "data W : Set where\n\
      \  w : @0 ℕ → ℕ → W\n\
       record R : Set where\n\
      \  constructor r\n\
      \  field\n\
      \    @0 hidden : ℕ\n\
      \    shown : ℕ\n\
       open R\n";
    (* [g] reads one field of [w]: the erased one only sometimes. *)
    add
      (Printf.sprintf "g : W → ℕ\ng (w a b) = %s\n"
         (choose state
            [ "b"; "b"; "b"; "suc b"; "b + b"; "zero"; "a"; "a + b" ]));
    (* The functions are sometimes inside a module with an erased parameter
       [p] and a kept parameter [q]. *)
    let inside = pick state 2 = 0 in
    let indent = if inside then "  " else "" in
    if inside then add "module M (@0 p : ℕ) (q : ℕ) where\n";
    for f = 0 to functions - 1 do
      let variables = List.init arity.(f) (Printf.sprintf "x%d") in
      let all = if inside then variables @ [ "p"; "q" ] else variables in
      let scope = ref all in
      (* In an erased position anything in scope may be used. *)
      let rec expression ~erased depth =
        let atom () =
          match pick state 5 with
          | 0 -> "zero"
          | _ when !scope = [] -> "zero"
          | _ -> choose state !scope
        in
        if depth = 0 then atom ()
        else
          let sub () = expression ~erased (depth - 1) in
          match pick state 11 with
          | 0 | 1 -> atom ()
          | 2 -> "(suc " ^ sub () ^ ")"
          | 3 -> "(" ^ sub () ^ " + " ^ sub () ^ ")"
          | 4 ->
              "(g (w "
              ^ expression ~erased:true (depth - 1)
              ^ " " ^ sub () ^ "))"
          | 5 -> (
              let record =
                "(r " ^ expression ~erased:true (depth - 1) ^ " " ^ sub () ^ ")"
              in
              match pick state 3 with
              | 0 -> "(hidden " ^ record ^ ")"
              | _ -> "(shown " ^ record ^ ")")
          | 6 ->
              (* The binder is erased, so the body may only mention it in
                 erased positions. *)
              let body = choose state [ "z"; "zero"; "(suc zero)" ] in
              "((λ (@0 z : ℕ) → " ^ body ^ ") " ^ sub () ^ ")"
          | 7 ->
              "(proof "
              ^ expression ~erased:true (depth - 1)
              ^ " refl " ^ sub () ^ ")"
          | _ when f = 0 -> atom ()
          | _ ->
              let callee = pick state f in
              let arguments =
                List.init arity.(callee) (fun k ->
                    expression
                      ~erased:(erased || erased_parameter.(callee).(k))
                      (depth - 1))
              in
              "(f" ^ string_of_int callee ^ " "
              ^ String.concat " " arguments
              ^ ")"
      in
      let binders =
        List.mapi
          (fun k name ->
            if erased_parameter.(f).(k) then "(@0 " ^ name ^ " : ℕ) → "
            else "(" ^ name ^ " : ℕ) → ")
          variables
      in
      add
        (Printf.sprintf "%s%sf%d : %sℕ\n" indent
           (if erased_definition.(f) then "@0 " else "")
           f (String.concat "" binders));
      let clause patterns =
        add
          (Printf.sprintf "%sf%d %s = %s\n" indent f
             (String.concat " " patterns)
             (expression ~erased:erased_definition.(f) (1 + pick state 3)))
      in
      (* Splitting on the first parameter is refused when it is erased. *)
      if pick state 4 = 0 then (
        let rest = List.tl variables in
        scope := List.tl all;
        clause ("zero" :: rest);
        scope := all;
        clause ("(suc x0)" :: rest))
      else clause variables
    done;
    (if inside then
       let f = functions - 1 in
       add
         (Printf.sprintf "top : ℕ\ntop = M.f%d zero (suc zero)%s\n" f
            (String.concat "" (List.init arity.(f) (fun _ -> " zero")))));
    Buffer.contents buffer
  in
  let source name body =
    "{-# OPTIONS --erasure #-}\nmodule " ^ name ^ " where\n"
    ^ Source_cases.prelude
    ^ "proof : (@0 n : ℕ) → n ≡ n → ℕ → ℕ\nproof n _ m = m\n" ^ body
  in
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error _ -> 'R'
  in
  let cases seed count =
    let state = ref seed in
    List.init count (fun i -> (Printf.sprintf "E%d" i, generate state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 3,000 cases from seed 2, in order:
     [A]ccepted or [R]ejected. Every rejection is VariableIsErased or
     DefinitionIsErased, and agx agrees on every case. *)
  let agda =
    "ARRRRARRRRRRRRRRRRRRARARARRRRRRRRRRRARRRRRRRARRRRRRRRRRRARRARRRRRRRRRRAARARRRARRARARARRARRRRRARARRRRRRRRRARARRRAAARRARRRAARRRARRRRARRRRRAARARRRARRRRRRRARRRARRRRRRAARRRARARARRARRRRARRRRRAARRAARRRRAARRRRRRRRRRRRRARAARRARRRRRRRRAARRARARARRRARARARAARRRARRRRRARRAARRARRRRRRRRRRRRRRRARRRARRRRARRRRRARRRRRRRRRRRARRRRRARRRRRARRRRRRRRRRARRRRRRARRARARRRARRRRRRRRRRRRRARRRRRRRRARRRARRRRRRRRRRAARRARRAARRRARRRARRRARARRRRRRRAAAARARRRRRARRRRRRRRRRRARRRRRARRRARRRRRRRRRRRRRRRRAARRRRARRRRRRRRRRRRRRAARRRARRRARARRRRARRRRARRRRRARRRRRRRAARRRRARRRRRRRRRRAARRRRARRRRARRRRRARRRRRAARRRARRAARARRRRRARRRRARRAARAARRRRRRRRRRRRRRRRRRARAARRRRARRRRRRRRRAAARRRARRRRRARRAARARRRARRRRRRRARRRRRRRARRRARRRARRRRAARRRRAARARRRRRRARRRRAARRARRAARRRARRRRRARAARRRRRARRAARRRRRARRRARRRRARRRRRRRRRRRRRRRRRRRARAARARRRRRRRRRRRRARRRRRRRRRRRRRAARRRRRARRRAARRRRRRARRRRRRRRARARRRRARRRARARARARRRRRRAAARRRRRRARRRRRRRRRRRRRRAARRRRRRRRARRRARARARRRRRARRRRARRRRRRRAAARARRARRRRRRRRAARRRRARRARARRRRARRRRRRRARRARRARRRRRRRARRRRRRRARARRARRRRRRRRRRRARRRRRRARARARRRRRRRRRRRRARRRARRARRRRARRRRRARRRRRRRRRRRRARRARAARRRRRRRRRRRRRRRRRRRAARARAARAARRRRRRAARRAARRAARRRRRARRRARARRRRAARAARRAARRRRRRRRRRRRARARRRRRARAARRRRRARRRRRARARRRRRRARRRRRARRRRRRRRRRRRRRRRRRRRARAARARRRRRRARRRRRRRRARRRARRRRAARRRRAARRRARRRRRRRRRRARRRRARRRRRRARRARRRRRAARRRRRRRRARARRAARRRRRRRRRRARRRRRRRRRRRRRRARRARRARRRRRARRRRRRARRRRRARRRRRARRRRRRRRRRRRRRRRAARRRARRRRRRRRRRRRARRARRRRRRRRRRRRRRRRRRARRARRARRRRRARAAARARRRRARARRRRRRRAARRRRRRRRRRRARRRRRRRRRRAAARRRRRRRARRRRRRRRRRRRRRRRRRRRRAAARAARRRRRRRRRRRRRRRRRRRRRRRRRRARRARRARRARAAARRRRRARAARRRRARRARARRRRARRARARRRAARRRRRRRRRRRRRRRARRARARRRRRRARRRRARRRRRRARARRARRRRAARRRRRRRRRRRARRRRARARRAARARRARRRARRRRARARRRRRRARRARARARARRRRRRRRRRRARRRARRRRRARRRRRARARRRARRRRRRRRARRARRRAARRRRARRRRRRRRRRRRRRRRRRARARRRRRRRRRRRRRRRRARRRRRAARRRRRARRARRRRRRRRRAARRARARARRRRARRRRRRRARRRRRAARRRRRRRRRRARRRRRRRRRRRRRARRRRARRRRRARRRRRRRARRRRAAARRRARRARAAARRRRARRRARRRRRARRRRRRRARRRRRRRRRRRRARRRRRRRARRRARRRRRRRRRRRRRRRRRRRAARRRARRARRAARRRRRRRRRRRRARRRRRRARRAARRRRRARRRRRRRRRARRRRARARRRRRRRAARARRRRRRRRRRARRRRARRARRRARRRRARRRRRRRARRRARRRRRRARRRRRARRRRARRARRRRRRRRARRARRRRARRRRRRRRRRRRRARRRRAARRRRRRARARRRRRAAARRRRRRRRARRRRRARAARRRRRARRRRRRRRRRRAARARAARRRRRRRARRRRRRRAARRARRRARARARRRRAARRARRARRAARRARARAAARRRRAARRARRRRRRRRAARAARRRRRRARARRRARRARRARRRRRRRRRRRRRRRRRRRRRRRRRARARRRRRARRARARARRAARRARRRRRRRRRARRRAAARRARARRARARRARARRRARRRRRARRRARARRRRRRRARRRRARRARAARRRRRARARRRRARRRRRRRRRRARRRRRARRRRAARARRRRRARRRRARRRRRRRRRRRRRARARRRAARARRRRAARARRRRRRRRARRRRRRRRRRRRRRRARARAARRRRRRRARRRRRRARRRRRRRRARRRRRRRAARRRRRRARRRAARRRRARRRRRRAARARRRARRRARRAARARARARRRRRRARRRRARRRRRRARRRRRRRRRRARARRRRRARRRRARRRARRRRRRRRRRRRARRRRRRRRRRRRRRRRARRRRRRRRARRRRRRRRARRRRARRARRRRARARRRRRRARRRRRRRRAAARRRRAARRRRRRARRRRRRRRRRRRARARRRRRRRRRRRRRRRRRARRRARRRARRRARRRRARRRRRRARRRRRRRRARRRRRARRRRRRRRRRRARRRRRARRRRRRRARRRAAAAAARAARRRRRRARARRRRARRRRRRRARRRRRRRARRRRRRRRRRARRRRRRRRRARRRRARRRARRRRRRRRRRRARRRARRRRRARRRRRARRRRARRRARRARRARRARRRRRRRRRRRRRRRRRRRRRRRARRRRRRRRAARRRRRRRRRAARAARRRRRRRRRRRRRRRAARRRRRRARARR"
  in
  it "should decide generated erasure uses as pinned Agda does" (fun () ->
      let cases = cases 2 3000 in
      Test.equal_string ~expected:"4b48be0d2baef65915fd2c13d61d9ac3"
        (Digest.to_hex
           (Digest.string (String.concat "\000" (List.map snd cases))));
      let disagree = ref [] in
      List.iteri
        (fun i (name, body) ->
          let actual = verdict name body in
          if actual <> agda.[i] then
            disagree :=
              Printf.sprintf "E%d: agx %c, Agda %c\n%s" i actual agda.[i] body
              :: !disagree)
        cases;
      match List.rev !disagree with
      | [] -> ()
      | first :: _ as all ->
          Test.failf "%d cases disagree; the first:\n%s" (List.length all) first);
  match Sys.getenv_opt "AGX_ERASURE_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_ERASURE_SEED") in
          let count = int_of_string (Sys.getenv "AGX_ERASURE_COUNT") in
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
