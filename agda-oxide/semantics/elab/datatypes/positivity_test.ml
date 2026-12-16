let describe = Test.describe
let accepts, rejects = Source_cases.(accepts, rejects)

let () =
  describe "positivity" @@ fun it ->
  it "should ensure that strictly positive datatypes are accepted" (fun () ->
      accepts
        {|
data Tree : Set where
  leaf : Tree
  node : (ℕ → Tree) → Tree
data Rose : Set where
  rose : List Rose → Rose
data W (A : Set) (B : A → Set) : Set where
  sup : (a : A) → (B a → W A B) → W A B
|});
  it "should ensure that an occurrence left of an arrow is rejected" (fun () ->
      rejects "data Bad : Set where\n  bad : (Bad → ℕ) → Bad\n"
        "Bad is not strictly positive";
      rejects "data Bad : Set where\n  bad : ((Bad → ℕ) → ℕ) → Bad\n"
        "Bad is not strictly positive";
      rejects "data Bad (A : Set) : Set where\n  bad : (Bad A → A) → Bad A\n"
        "Bad is not strictly positive");
  it "should accept a negative occurrence under --no-positivity-check"
    (fun () ->
      (* Pinned Agda 2.8.0 accepts this module without a warning. *)
      let source = "data Bad : Set where\n  bad : (Bad → ℕ) → Bad\n" in
      accepts ~options:"{-# OPTIONS --no-positivity-check #-}\n" source;
      rejects ~options:"{-# OPTIONS --safe --no-positivity-check #-}\n" source
        "--safe mode does not allow OPTIONS pragma --no-positivity-check";
      (* Agda's [checkInduction] is skipped as well. *)
      let record = "record R : Set where\n  field f : R\n" in
      accepts ~options:"{-# OPTIONS --no-positivity-check #-}\n" record;
      rejects record
        "Recursive record R needs to be declared as either inductive or \
         coinductive");
  it "should ensure that an occurrence under an unknown function is rejected"
    (fun () ->
      (* Nothing is known about how a variable uses its argument. *)
      rejects
        "data Bad (F : Set → Set) : Set where\n  bad : F (Bad F) → Bad F\n"
        "Bad is not strictly positive";
      rejects
        {|
Not : Set → Set
Not A = A → ⊥
data Bad : Set where
  bad : Not Bad → Bad
|}
        "Bad is not strictly positive");
  it "should read the occurrences that a POLARITY pragma declares" (fun () ->
      (* Each verdict and message is pinned Agda 2.8.0's. *)
      let with_pragma ?(arguments = "Set → Set") pragma field =
        "postulate F : " ^ arguments ^ "\n{-# POLARITY F " ^ pragma
        ^ " #-}\ndata D : Set where\n  c : " ^ field ^ " → D\n"
      in
      accepts (with_pragma "++" "F D");
      accepts (with_pragma "_" "F (D → ⊥)");
      rejects (with_pragma "+" "F D")
        "D is not strictly positive, because it occurs in the first argument \
         of F in the type of the constructor c in the definition of D";
      rejects
        (with_pragma "-" "F (F D)")
        "D is not strictly positive, because it occurs in the first argument \
         of F in the first argument of F in the type of the constructor c in \
         the definition of D";
      (* An unknown polarity reads as [*]. *)
      rejects (with_pragma "x" "F D") "D is not strictly positive";
      (* An argument without a polarity is used in arbitrary ways. *)
      rejects
        (with_pragma ~arguments:"Set → Set → Set" "++" "F ℕ D")
        "D is not strictly positive, because it occurs in the second argument \
         of F";
      accepts (with_pragma ~arguments:"Set → Set → Set" "++ *" "F D ℕ");
      (* The pragma may follow the datatype that uses the postulate. *)
      accepts
        "postulate F : Set → Set\n\
         data D : Set where\n\
        \  c : F D → D\n\
         {-# POLARITY F ++ #-}\n";
      (* A postulate of a parameterised module takes its parameters first,
         and an application of the module keeps the polarities. *)
      accepts
        "module N (A : Set) where\n\
        \  postulate G : Set → Set\n\
        \  {-# POLARITY G ++ #-}\n\
         open N ℕ\n\
         data D : Set where\n\
        \  c : G D → D\n";
      (* A pragma for a function or a datatype has no effect. *)
      rejects
        "F : Set → Set\n\
         F X = X → ⊥\n\
         {-# POLARITY F ++ #-}\n\
         data D : Set where\n\
        \  c : F D → D\n"
        "D is not strictly positive, because it occurs to the left of an arrow \
         in the type of the constructor c";
      (* Agda.Builtin.IO declares IO strictly positive in both arguments. *)
      accepts
        "open import Agda.Builtin.IO\ndata D : Set where\n  c : IO D → D\n")

(* Generated mutual blocks compared with pinned Agda 2.8.0. *)
let () =
  describe "positivity differential" @@ fun it ->
  (* A linear congruential generator, so the cases do not depend on the
     standard library's [Random]. *)
  let next state =
    state := ((!state * 1103515245) + 12345) land 0x7fffffff;
    !state lsr 8
  in
  let pick state n = next state mod n in
  let helpers =
    {|data Box (A : Set) : Set where
  box : A → Box A
data Neg (A : Set) : Set where
  neg : (A → ℕ) → Neg A
data Fn (A B : Set) : Set where
  fn : (A → B) → Fn A B
record Wrap (A : Set) : Set where
  field unwrap : A
Id : Set → Set
Id X = X
Not : Set → Set
Not X = X → ⊥
Const : Set → Set
Const X = ℕ
Sel : Bool → Set → Set
Sel true X = X
Sel false X = X → ℕ
|}
  in
  (* A mutual block of one to three types D0…, each a data type or an
     inductive record, some with a parameter A, possibly with a type G0 and
     a type family H0 : Bool → Set defined in the block, and possibly a data
     type E after the block that uses the group. With [early], the block
     may define G0 and H0 before the types, so their clauses are complete
     when the constructor types are checked. *)
  let generate ~early state =
    let early = early && pick state 2 = 0 in
    let types = 1 + pick state 3 in
    let parameter = Array.init types (fun _ -> pick state 3 = 0) in
    let record = Array.init types (fun _ -> pick state 5 = 0) in
    let synonym = pick state 3 = 0 in
    let family = pick state 4 = 0 in
    let outer = pick state 3 = 0 in
    (* [local] is the extra atom in scope: the parameter A or E. The bodies
       of G0 and H0 mention neither. *)
    let rec ty ~local ~defined depth =
      let atom () =
        match pick state 7 with
        | 0 -> "ℕ"
        | 1 when defined && synonym -> "G0"
        | 2 when defined && family -> (
            match pick state 3 with
            | 0 -> "((b : Bool) → H0 b)"
            | 1 -> "(H0 true)"
            | _ -> "(H0 false)")
        | (3 | 4) when local <> "" -> local
        | _ ->
            let j = pick state types in
            if parameter.(j) then
              Printf.sprintf "(D%d %s)" j
                (ty ~local ~defined (max 0 (depth - 1)))
            else Printf.sprintf "D%d" j
      in
      if depth = 0 then atom ()
      else
        let sub () = ty ~local ~defined (depth - 1) in
        match pick state 14 with
        | 0 | 1 | 2 -> atom ()
        | 3 -> Printf.sprintf "(%s → %s)" (sub ()) (sub ())
        | 4 -> Printf.sprintf "(ℕ → %s)" (sub ())
        | 5 -> Printf.sprintf "(List %s)" (sub ())
        | 6 -> Printf.sprintf "(Box %s)" (sub ())
        | 7 -> Printf.sprintf "(Neg %s)" (sub ())
        | 8 -> Printf.sprintf "(Fn %s %s)" (sub ()) (sub ())
        | 9 -> Printf.sprintf "(Wrap %s)" (sub ())
        | 10 -> Printf.sprintf "(Id %s)" (sub ())
        | 11 -> Printf.sprintf "(Not %s)" (sub ())
        | 12 -> Printf.sprintf "(Const %s)" (sub ())
        | _ -> (
            match pick state 3 with
            | 0 -> Printf.sprintf "((b : Bool) → Sel b %s)" (sub ())
            | 1 -> Printf.sprintf "(Sel true %s)" (sub ())
            | _ -> Printf.sprintf "(Sel false %s)" (sub ()))
    in
    let field i =
      ty ~local:(if parameter.(i) then "A" else "") ~defined:true (pick state 4)
    in
    let keyword i = if record.(i) then "record" else "data" in
    let header i =
      Printf.sprintf "%s D%d%s : Set" (keyword i) i
        (if parameter.(i) then " (A : Set)" else "")
    in
    let result i =
      if parameter.(i) then Printf.sprintf "D%d A" i else Printf.sprintf "D%d" i
    in
    let body i indent =
      let buffer = Buffer.create 128 in
      if record.(i) then (
        Buffer.add_string buffer (indent ^ "inductive\n" ^ indent ^ "field\n");
        for k = 0 to pick state 2 do
          Buffer.add_string buffer
            (Printf.sprintf "%s  f%d%d : %s\n" indent i k (field i))
        done)
      else
        for k = 0 to pick state 3 do
          Buffer.add_string buffer (Printf.sprintf "%sc%d%d : " indent i k);
          for _ = 1 to pick state 3 do
            Buffer.add_string buffer (field i);
            Buffer.add_string buffer " → "
          done;
          Buffer.add_string buffer (result i);
          Buffer.add_char buffer '\n'
        done;
      Buffer.contents buffer
    in
    let closed () = ty ~local:"" ~defined:false (1 + pick state 3) in
    let buffer = Buffer.create 512 in
    let add = Buffer.add_string buffer in
    if pick state 2 = 0 then (
      add "mutual\n";
      let functions () =
        if synonym then add ("  G0 : Set\n  G0 = " ^ closed () ^ "\n");
        if family then
          add
            ("  H0 : Bool → Set\n  H0 true = " ^ closed () ^ "\n  H0 false = "
           ^ closed () ^ "\n")
      in
      if early then functions ();
      for i = 0 to types - 1 do
        add ("  " ^ header i ^ " where\n");
        add (body i "    ")
      done;
      if not early then functions ())
    else (
      for i = 0 to types - 1 do
        add (header i ^ "\n")
      done;
      if synonym then add "G0 : Set\n";
      if family then add "H0 : Bool → Set\n";
      let functions () =
        if synonym then add ("G0 = " ^ closed () ^ "\n");
        if family then
          add ("H0 true = " ^ closed () ^ "\nH0 false = " ^ closed () ^ "\n")
      in
      if early then functions ();
      for i = 0 to types - 1 do
        add
          (Printf.sprintf "%s D%d%s where\n" (keyword i) i
             (if parameter.(i) then " A" else ""));
        add (body i "  ")
      done;
      if not early then functions ());
    if outer then (
      add "data E : Set where\n";
      for k = 0 to pick state 2 do
        add (Printf.sprintf "  e%d : " k);
        for _ = 0 to pick state 2 do
          add (ty ~local:"E" ~defined:true (1 + pick state 3));
          add " → "
        done;
        add "E\n"
      done);
    Buffer.contents buffer
  in
  let source name body =
    "module " ^ name ^ " where\n" ^ Source_cases.prelude ^ helpers ^ body
  in
  (* [A]ccepted, rejected for [P]ositivity, or rejected for an [O]ther
     reason. *)
  let verdict name body =
    match Source_cases.check ~bare:true (source name body) with
    | Ok _ -> 'A'
    | Error (diagnostic : Check.diagnostic) ->
        if Test.contains diagnostic.message "not strictly positive" then 'P'
        else 'O'
  in
  let cases ?(early = false) seed count =
    let state = ref seed in
    List.init count (fun i ->
        let name = Printf.sprintf "P%d" i in
        (name, generate ~early state))
  in
  (* Pinned Agda 2.8.0's verdicts on the 1,500 cases from seed 2, in order:
     [A]ccepted or rejected for [P]ositivity. No case is rejected for another
     reason. *)
  let agda =
    "PAPPPAPAPPAAAPAPAPPPPAPPAAPAAPPAPAPPPPAAAPPPPPPAAAAAPPPPAPPPPAPPPPPPPPPPPAAPAPPPAPPPAAPAPPPPPAPPPAPAAAAAPPAAPPPPPPPPPPAAAAPAPAAAPPPAAAAAAPAAAAPPPAAAAAPPAAPPPPAPAPAPPPPPPPAAAPAPPPPPAPPPAPPAPPPAPPPPAAPAPPAPPPPAPAPPPPPAPPPAPPPPAPPAAAAAAPPPPPAAPPPAAAAPPAPAPPAPAAPAAPAAAPPPPAAPPPPPAAPPPPAPPPPPAAPAAPAPPPPPPPPPPAPAAPPAPPAAPAPAPPPPPPPPPPAAAPPAPPAAAAPAAPPAAAPPAPPPPAPAPPAPAPAAPAAPAAPPPAAAAPPAAAAPPAPPAAPPPPAPAAAPPPPPAAAPAPAPAPPPAAAAPPPPPAPPPPPPAPPPPPAPPAPPPPAPAPPPPAPPPPAPPAAAPPAPAPPAPAPPAPPAAAAPPPPAAPAPPPPPAPPAPPPAPPPAPPPPPAPAPPPPAAPPAPPPPPPPPAAAAPAAAPPAPPAPPPPPPAAPAAAPAAAAPPPPPAPPAPPAPPAAPAAPAPAPAAAAPPPPAPAPPPPPAPPPAPAPPAPAPPAPPPPPAPAAPPAAAAPAAPPPPPPAPPPAPPAPPAPPAPAAPPPPPPAPPAPPAAPPPAPAAPPPPPPPAPAPAPPAAPPAPPAPPPPAPAPPPPAPPAAPAPPPPPAAAPAPPAAAPPAPPPAPAPPAPAPAPPPAAPAAAPPAPAPPAAPAPPPAAPAPPAAPAAPPAAPPPPAAPPPPPAPAAAPPPPPAPAPAAPAPPPAPAAPPAPPPPPPAPPAPAPPPAPPAPPAAAAPAPPPAPPPPPPPPAPAAPPAAPPAPAAPPPAAPAPAAPAPAAAPPPPPPAAPPAPPAAAAPPPPPPPPPPPPPAPPAAAAAPPPPPAPAPPPPPAPPAPPPPPPPAAPPPAAPPPPPPAAPPPPAPPAPPAPAPPPPPAAAPPPAPPAPPPAPPPPPPPPAPPPPAPPPAPAAPAAPAPAPPAAAAPAPAPPAPPAPPPAPPPPPPAPAPPAPPPAPAAAAAAPPAPPPAAPPAPPPPPPAPAPAPPPAPPAAAPAAAPPAAAPAPAAPPAPPPPPAPPPAPPPPAPAAPAAAAAPPAAAPAPAPAPPPPAAPPAAPAAAPAPPPPAPPPAPPPPAPPPPPAPAAPPAAPAPPPPPPAAPAAAPAPPPPPPPPAPAPPAPPPAAPPAPPPPPAPPPPPPAPPAPPPPAAPPAAAPPAPAPAAAPPPAPPPPAAPPPAPPPPPPAPAPPPPPPPPPPAAPPPPAPAAAPAPPAAPPAAAPPPPPPAPAPAPPPPPAPAAPPPPPPPAPAPAPPAAPAPPPPAAPAAAPAAPPAAAAPPPPPPAPAAPPAPPPPPPPPAPPPAAAAAPAAPPAAPAPAPAAAAAAAPPAAPAPAPAPPPPPAPAPPPPAAAAAAPPAAPAAPPAPAPAAPPPAAAAAPPPPPA"
  in
  let differential ?early seed digest agda =
    let cases = cases ?early seed (String.length agda) in
    Test.equal_string ~expected:digest
      (Digest.to_hex
         (Digest.string (String.concat "\000" (List.map snd cases))));
    let disagree = ref [] in
    List.iteri
      (fun i (name, body) ->
        let actual = verdict name body in
        if actual <> agda.[i] then
          disagree :=
            Printf.sprintf "P%d: agx %c, Agda %c\n%s" i actual agda.[i] body
            :: !disagree)
      cases;
    match List.rev !disagree with
    | [] -> ()
    | first :: _ as all ->
        Test.failf "%d cases disagree; the first:\n%s" (List.length all) first
  in
  it "should decide generated mutual blocks as pinned Agda does" (fun () ->
      differential 2 "8642e220b849d62eb495b1dff3acea6d" agda);
  it "should decide blocks that define their functions first as Agda does"
    (fun () ->
      (* Pinned Agda 2.8.0's verdicts on the first 1,000 cases from seed 6
         with [early]. Before agx read constructor types as written, it
         accepted five of them that Agda rejects. *)
      differential ~early:true 6 "d840bb8ac0cdd99423bf6aaa46e381d2"
        "PPAPAPAAPPPPAAPPPPAPPPPPPPAAAAAPAPPAPPPAAPAPPPAAPPAPAPAPAPPAAPPPPPPPAPPPPAAPPPPAPPAPAAPPPAPPAPAAPPAAPAPAPPPPPPAAPAPPPAPPPPAAAAAPPPAAPPPPPPPPAPPAPAPAPPAPPPPAPPAAAPPPPPAAPPAAAPAAPPAAAPPPAAAAPPPAAPAAPPAPPPPPAPPPAPPPPPPAPAPPAPAAPAAPPPAPPPAPPPAPPAPAAPAAPPPPAPPPPAPAPPPAPAPAPAPPAPAAPPAAPPPPPAAAAPPPPAPPAPPPPAPAPAPAPPPPPAAPPPPPPPPAAPAPPAAPAPPAPAAPPPAAPPAPPPPAPPAPAAAPPPPPAAPPAAPAPPAPAAPPPPAAAPPPPAPAAAAAAPPPPPPPPAPAPAPPAAAAPAAPPAAPPPPPAAPPPPPAPPPPPPPPAPAPPAPAAPPAAPPPPAAPAAPPPAPAAAAPPPPAPAAAPPPAPPAAPPAAPPAAPPPAAAAAPAAPPAAAPPPPPPAPPAAAPAAAAPPAPAPAPAPPAPAPAAAAAPPPPPPAAAAPPAAPAPPPAAAAPPAAPPAAAAPPPAPAPPAAPPPAPAPPAAPPAPAAPAAPPAAPPAAAPAPPPPAPAPPPAPPPPPAPAPPAPPAPPAPAPPAPAAAAPAAPPPPAPPPPPAAPAAPAPAPPAPPPPPAAAPPPAPPAPAAPPPAPPAAPAPAPPPPAAPAAAPAAPAAPPAPAPPAPPPAAAPAAAPAPPAAPAAAAPPPPPAPPPAAPAPAPPPPAAAAPAPPAPAAAPAPAPAPAPAAAAPAPPAAPAPAAPAAPPPPPPPPPAAPPAPAPPAAAPPAPPAAAPAPPPPAPPPAPAAPPAAAPAPAPPPPPPPPPPPPPPAAPPAPAPPAAPPAPPAAPAPPPPPPPAPAPPAPPPPAPPPPAAPAPPPPPPPAPPPPAPAPPPPAAPPAPPPAPPPPAPPPAAPAAAPAAPPAPAPPAAPAAPPPAPPPA");
  match Sys.getenv_opt "AGX_POSITIVITY_DUMP" with
  | Some directory ->
      it "should dump the generated cases" (fun () ->
          let seed = int_of_string (Sys.getenv "AGX_POSITIVITY_SEED") in
          let count = int_of_string (Sys.getenv "AGX_POSITIVITY_COUNT") in
          let early = Sys.getenv_opt "AGX_POSITIVITY_EARLY" = Some "1" in
          List.iter
            (fun (name, body) ->
              let text = source name body in
              let channel =
                open_out_bin (Filename.concat directory (name ^ ".agda"))
              in
              output_string channel text;
              close_out channel;
              Printf.printf "%s %c\n" name (verdict name body))
            (cases ~early seed count))
  | None -> ()
