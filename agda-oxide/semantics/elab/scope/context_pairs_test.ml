let fixture, refine, check = Pair_slots_test.(fixture, refine, check)

let pack, tails, head_of, head, tail =
  Pair_slots_test.(pack, tails, head_of, head, tail)

let x, y, z = Pair_slots_test.(x, y, z)
let x_slot, y_slot, z_slot = Pair_slots_test.(x_slot, y_slot, z_slot)
let rigid, operand = Pair_slots_test.(rigid, operand)

let register ~three ~set it =
  it "should pass the head and the tail around a fixed function" (fun () ->
      let t = fixture ~three ~set in
      let identity =
        Term.VLam (Term.explicit "x", { Term.env = []; body = Term.Var 0 })
      in
      let value =
        pack t (head_of t z_slot) (pack t identity (rigid z_slot (tails t 2)))
      in
      check t (refine t value)
        ~fresh:[ x; y; head t z ]
        [ x; y; head t z; tail t 2 z ];
      let next = head_of t ~tails_first:1 z_slot in
      check t
        (refine t (pack t (head_of t z_slot) (pack t next value)))
        ~fresh:[ x; y; head t z ]
        [ x; y; head t z; head t (tail t 1 z) ]);
  it "should keep the free suffix after a constructed second field" (fun () ->
      let t = fixture ~three ~set in
      let middle = pack t (rigid y_slot []) (Term.VCon (t.literal, [])) in
      let after ?(owner = z_slot) ?(depth = 2) ?(last = t.second)
          ?(root = t.second) split =
        let path =
          List.init depth (fun i ->
              Term.EProj (1, if i = 0 then last else root))
        in
        let value =
          pack t (head_of t z_slot) (pack t middle (rigid owner path))
        in
        let heads = [ x; y; head t z ] in
        check t (refine t value) ~fresh:heads
          (if split then heads @ [ tail t 2 z ] else heads)
      in
      after true;
      after ~owner:y_slot false;
      after ~last:t.first false;
      after ~root:t.first false;
      after ~depth:1 false;
      after ~depth:3 false);
  it "should pass both heads and the tail after a copied projection" (fun () ->
      let t = fixture ~three ~set in
      let after_projection ?(owner = z_slot) ?(source = y_slot) ?(hidden = [])
          ?(projection = t.second) ?(depth = 3) split =
        let last =
          rigid owner (List.init depth (fun _ -> Term.EProj (1, projection)))
        in
        let value =
          pack t (head_of t z_slot)
            (pack t
               (head_of t ~tails_first:1 z_slot)
               (pack t (head_of t source) last))
        in
        let supplied = if hidden = [] then [ x; y ] else [ x ] in
        let heads = supplied @ [ head t z; head t (tail t 1 z) ] in
        check t (refine t ~hidden value)
          ~fresh:(supplied @ [ head t z ])
          (if split then heads @ [ tail t 3 z ] else heads)
      in
      after_projection true;
      after_projection ~source:z_slot false;
      after_projection ~owner:y_slot false;
      after_projection ~hidden:[ y_slot ] false;
      after_projection ~projection:t.first false;
      after_projection ~depth:2 false;
      after_projection ~depth:4 false);
  it "should pass the head and the tail around a copied variable" (fun () ->
      let t = fixture ~three ~set in
      let copied ?(source = y_slot) ?(owner = z_slot) ?(hidden = [])
          ?(projection = t.second) ?(depth = 2) split =
        let last =
          rigid owner (List.init depth (fun _ -> Term.EProj (1, projection)))
        in
        let value = pack t (head_of t z_slot) (pack t (rigid source []) last) in
        let supplied = if hidden = [] then [ x; y ] else [ x ] in
        let heads = supplied @ [ head t z ] in
        check t (refine t ~hidden value) ~fresh:heads
          (if split then heads @ [ tail t 2 z ] else heads)
      in
      copied true;
      copied ~hidden:[ y_slot ] false;
      copied ~source:z_slot false;
      copied ~owner:y_slot false;
      copied ~projection:t.first false;
      copied ~depth:1 false;
      copied ~depth:3 false);
  it "should pass the tail beside a function that is constantly a constructor"
    (fun () ->
      let t = fixture ~three ~set in
      let constant ?(owner = z_slot) ?(projection = t.second)
          ?(body = Term.Con t.literal) ?(binder = Term.explicit "x") split =
        let lambda = Term.VLam (binder, { Term.env = t.ctx.env; body }) in
        let value =
          pack t lambda (rigid owner [ Term.EProj (1, projection) ])
        in
        check t (refine t value) [ x; y; (if split then tail t 1 z else z) ]
      in
      constant true;
      constant ~body:(head t (Term.Var 1)) false;
      constant ~body:(Term.Var 0) false;
      constant ~owner:y_slot false;
      constant ~projection:t.first false;
      constant ~binder:{ (Term.explicit "x") with erased = true } false);
  it "should pass the free fields around the fixed fields of a longer record"
    (fun () ->
      let t = fixture ~three ~set in
      let third =
        Term.add_global t.core ~name:"third" ~type_:(Term.Def t.first)
          ~type_value:set Term.Axiom
      in
      let projections = [| t.first; t.second; third |] in
      let info = Term.datatype_info t.core t.data in
      let define ?(irrelevant = false) ?(eta = true) () =
        (Term.global t.core t.data).definition <-
          Term.Datatype
            {
              info with
              eta;
              projections;
              irrelevant = [| false; irrelevant; false |];
            }
      in
      let field ?(owner = z_slot) ?(id = -1) index =
        let id = if id < 0 then projections.(index) else id in
        rigid owner [ Term.EProj (index, id) ]
      in
      let literal fields = Term.VCon (t.literal, List.map operand fields) in
      let read index = Term.Proj (z, index, projections.(index)) in
      let refined ?hidden first second third =
        refine t ?hidden
          (Term.VCon (t.pair, List.map operand [ third; second; first ]))
      in
      let splits ctx free = check t ctx (x :: y :: List.map read free) in
      let keeps ctx = check t ctx [ x; y; z ] in
      define ();
      splits (refined (field 0) (literal []) (field 2)) [ 0; 2 ];
      splits (refined (literal []) (field 1) (field 2)) [ 1; 2 ];
      splits
        (refined (field 0) (literal [ rigid x_slot [] ]) (field 2))
        [ 0; 2 ];
      splits (refined (literal []) (literal []) (literal [])) [];
      (* Nothing is fixed, or a field is not where it was. *)
      keeps (refined (field 0) (field 1) (field 2));
      keeps (refined (field 0) (literal []) (field ~owner:y_slot 2));
      keeps (refined (field 0) (literal []) (field ~id:t.first 2));
      (* A fixed field still mentions the record, or a computed value. *)
      keeps (refined (field 0) (literal [ field 1 ]) (field 2));
      keeps (refined (field 0) (literal [ rigid z_slot [] ]) (field 2));
      keeps (refined (field 0) (Term.VDef (t.first, [])) (field 2));
      check t
        (refined ~hidden:[ x_slot ] (field 0)
           (literal [ rigid x_slot [] ])
           (field 2))
        [ y; z ];
      define ~eta:false ();
      keeps (refined (field 0) (literal []) (field 2));
      define ~irrelevant:true ();
      keeps (refined (field 0) (literal []) (field 2)))
