let fixture, refine, check = Pair_slots_test.(fixture, refine, check)

let pack, tails, head_of, head, tail =
  Pair_slots_test.(pack, tails, head_of, head, tail)

let x, y, z = Pair_slots_test.(x, y, z)
let x_slot, y_slot, z_slot = Pair_slots_test.(x_slot, y_slot, z_slot)
let rigid, operand = Pair_slots_test.(rigid, operand)

let register ~three ~set it =
  it "should keep the free suffix after heads copied from one parameter"
    (fun () ->
      let t = fixture ~three ~set in
      let copied_heads ?(receiver = x_slot) ?(masked = false) ?(alias = false)
          ?(last = z_slot) ?(depth = 5) ?(shift = 0) ?(repeat = false)
          ?(elide = false) split =
        let rec fields index =
          if index = depth then rigid last (tails t (depth + shift))
          else if elide && index = 3 then fields (index + 1)
          else
            let source = if index = 2 then receiver else x_slot in
            let tails_first = if repeat && index = 2 then 1 else index in
            pack t (head_of t ~tails_first source) (fields (index + 1))
        in
        let ctx =
          refine t ~hidden:(if masked then [ x_slot ] else []) (fields 0)
        in
        let source = rigid (if alias then y_slot else x_slot) [] in
        let ctx =
          {
            ctx with
            env = List.map operand [ fields 0; rigid y_slot []; source ];
          }
        in
        let supplied = if masked then [ y ] else [ x; y ] in
        check t ctx (supplied @ [ (if split then tail t depth z else z) ])
      in
      copied_heads true;
      copied_heads ~depth:3 true;
      copied_heads ~depth:8 true;
      copied_heads ~depth:9 false;
      copied_heads ~masked:true false;
      copied_heads ~alias:true false;
      copied_heads ~last:y_slot false;
      copied_heads ~receiver:y_slot false;
      copied_heads ~shift:1 false;
      copied_heads ~shift:(-1) false;
      copied_heads ~repeat:true false;
      copied_heads ~elide:true false);
  it "should pass the first projection when a pair supplies the other two"
    (fun () ->
      let t = fixture ~three ~set in
      let suffix ?(owner = z_slot) ?(source = y_slot) ?(hidden = [])
          ?(projection = t.first) split =
        let inner =
          rigid owner Term.[ EProj (0, t.first); EProj (0, t.first) ]
        in
        let middle =
          rigid source Term.[ EProj (1, t.second); EProj (0, projection) ]
        in
        let last = rigid y_slot (tails t 1) in
        let ctx = refine t ~hidden (pack t (pack t inner middle) last) in
        let supplied = if hidden = [] then [ x; y ] else [ x ] in
        check t ctx (supplied @ [ (if split then head t (head t z) else z) ])
      in
      suffix true;
      suffix ~owner:y_slot false;
      suffix ~source:x_slot false;
      suffix ~hidden:[ y_slot ] false;
      suffix ~projection:t.second false);
  it "should keep the tail after a copied parameter and fixed heads" (fun () ->
      let t = fixture ~three ~set in
      let parameter ?(owner = z_slot) ?(source = y_slot)
          ?(projection = t.second) ?(hidden = []) ?copied depth split =
        let spine = List.init depth (fun _ -> Term.EProj (1, projection)) in
        let fixed =
          match copied with
          | None -> pack t (rigid x_slot []) (rigid y_slot [])
          | Some slot -> rigid slot []
        in
        let rec build count =
          if count = 1 then rigid owner spine
          else pack t fixed (build (count - 1))
        in
        let ctx = refine t ~hidden (pack t (rigid source []) (build depth)) in
        let supplied = if hidden = [] then [ x; y ] else [ x ] in
        check t ctx (supplied @ [ (if split then tail t depth z else z) ]);
        if Option.is_some copied && split then
          (* A later binder keeps the whole pair. *)
          let binder =
            { (Term.explicit "m") with visibility = Term.Implicit }
          in
          check t
            (Context.bind t.core ctx "m" binder set)
            Term.[ Var 3; Var 2; Var 1; Var 0 ]
      in
      parameter 1 true;
      parameter 2 true;
      parameter 3 true;
      parameter 4 true;
      parameter 5 false;
      parameter ~copied:x_slot 2 true;
      parameter ~copied:y_slot ~source:x_slot 2 true;
      parameter ~copied:y_slot ~source:x_slot ~hidden:[ y_slot ] 2 false;
      parameter ~copied:z_slot 2 false;
      parameter ~copied:x_slot ~owner:y_slot 2 false;
      parameter ~copied:x_slot ~projection:t.first 2 false;
      parameter ~copied:x_slot 3 false;
      parameter ~owner:y_slot 4 false;
      parameter ~projection:t.first 4 false;
      parameter ~hidden:[ y_slot ] 1 false;
      parameter ~owner:y_slot 1 false;
      parameter ~source:z_slot 1 false;
      parameter ~projection:t.first 3 false);
  it "should keep a tail only while a later split fixes nothing else" (fun () ->
      let t = fixture ~three ~set in
      let define ctx value =
        Context.define t.core ctx "" (Term.explicit "") set value
      in
      let bind ctx name binder = Context.bind t.core ctx name binder set in
      let nullary id = Term.VCon (id, []) in
      (* [z] is [(x , y , z.2.2)]. The slots 4, 5 and 6 after it are the
         fields of the tuple in slot 3. *)
      let proof_split ?(first_slot = 4) ?(next_slot = 5) ?(last_slot = 6)
          ?(proof = t.literal) ?(next_proof = t.literal) ?(extra = false)
          ?(alias = false) ?(padding = 0) split =
        let value =
          pack t (rigid x_slot [])
            (pack t (rigid y_slot []) (rigid z_slot (tails t 2)))
        in
        let proofs =
          pack t (nullary proof)
            (pack t (nullary next_proof) (rigid last_slot []))
        in
        let tuple =
          pack t (rigid first_slot []) (pack t (rigid next_slot []) proofs)
        in
        let ctx = define (refine t value) tuple in
        let ctx =
          List.fold_left
            (fun ctx name -> bind ctx name (Term.explicit name))
            ctx [ "p"; "q"; "r" ]
        in
        let ctx =
          if alias then
            { ctx with env = operand (rigid 4 []) :: List.tl ctx.env }
          else ctx
        in
        let ctx =
          if extra then
            bind ctx "j" { (Term.explicit "j") with visibility = Term.Implicit }
          else ctx
        in
        let rec pad count ctx =
          if count = 0 then ctx else pad (count - 1) (define ctx (rigid 6 []))
        in
        let ctx = pad padding ctx in
        let argument slot =
          let variable = Term.Var (ctx.level - 1 - slot) in
          if split && slot = z_slot then tail t 2 variable else variable
        in
        let newer = if extra then [ 4; 5; 6; 7 ] else [ 4; 5; 6 ] in
        check t ctx (List.map argument ([ x_slot; y_slot; z_slot ] @ newer))
      in
      proof_split true;
      proof_split ~padding:20 true;
      proof_split ~padding:21 false;
      proof_split ~first_slot:1 false;
      proof_split ~last_slot:4 false;
      proof_split ~last_slot:7 false;
      proof_split ~first_slot:5 ~next_slot:4 false;
      proof_split ~proof:t.pair ~next_proof:t.pair false;
      proof_split ~proof:t.first ~next_proof:t.first false;
      proof_split ~proof:t.pair false;
      proof_split ~extra:true false;
      proof_split ~alias:true false)
