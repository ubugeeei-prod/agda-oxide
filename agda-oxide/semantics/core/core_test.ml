let require, equal_int, equal_string = Test.(require, equal_int, equal_string)
let raises, invalid_argument, fail = Test.(raises, invalid_argument, fail)
let cells values = List.map (fun value -> { Core.operand_raw = value }) values

let () =
  Test.describe "core" @@ fun it ->
  let set = Core.Sort (Core.Universe (Core.Def Core.level_zero)) in

  let set_value = Core.VSort (Core.VUniverse Core.zero_level) in

  let add st name type_ definition =
    Core.add_global st ~name ~type_ ~type_value:(Core.eval st [] type_)
      definition
  in

  let function_ () =
    Core.Function
      { Core.tree = None; Core.constant = None; Core.builtin = None }
  in

  (* data ℕ : Set where zero : ℕ; suc : ℕ → ℕ, and _+_ by cases on the first
   argument. *)
  let naturals st =
    let nat =
      add st "ℕ" set
        (Core.Datatype
           {
             Core.parameters = 0;
             Core.indices = 0;
             Core.constructors = [||];
             Core.record = false;
             Core.eta = false;
             Core.projections = [||];
             Core.transport_parameters = [||];
             Core.irrelevant = [||];
             Core.positive = [||];
             Core.defined = false;
           })
    in
    let zero =
      add st "zero" (Core.Def nat)
        (Core.Constructor
           {
             Core.datatype = nat;
             Core.ordinal = 0;
             Core.parameters = 0;
             Core.fields = 0;
             Core.index_fields = None;
           })
    in
    let suc =
      add st "suc"
        (Core.Pi (Core.explicit "n", Core.Def nat, Core.Def nat))
        (Core.Constructor
           {
             Core.datatype = nat;
             Core.ordinal = 1;
             Core.parameters = 0;
             Core.fields = 1;
             Core.index_fields = None;
           })
    in
    (match (Core.global st nat).Core.definition with
    | Core.Datatype info ->
        info.Core.constructors <- [| zero; suc |];
        info.defined <- true
    | _ -> fail "not a datatype");
    let plus =
      add st "_+_"
        (Core.Pi
           ( Core.explicit "m",
             Core.Def nat,
             Core.Pi (Core.explicit "n", Core.Def nat, Core.Def nat) ))
        (function_ ())
    in
    (match (Core.global st plus).Core.definition with
    | Core.Function fn ->
        fn.Core.tree <-
          Some
            (Core.Bind
               (Core.Bind
                  (Core.Split
                     {
                       slot = 0;
                       data = nat;
                       index_refinements = None;
                       branches =
                         [:
                           Some (0, Core.Body (Core.Var 0));
                           Some
                             ( 1,
                               Core.Body
                                 (Core.App
                                    ( Core.Con suc,
                                      Core.App
                                        ( Core.App (Core.Def plus, Core.Var 0),
                                          Core.Var 1 ) )) );
                         :];
                     })))
    | _ -> fail "not a function");
    (nat, zero, suc, plus)
  in

  let rec numeral zero suc count =
    if count = 0 then Core.Con zero
    else Core.App (Core.Con suc, numeral zero suc (count - 1))
  in
  it "should ensure that beta reduction and quotation agree" (fun () ->
      let st = Core.create () in
      let identity = Core.Lam (Core.explicit "x", Core.Var 0) in
      let applied = Core.App (identity, set) in
      require
        (Core.quote st 0 (Core.eval st [] applied) = set)
        "beta redex did not reduce";
      require
        (Core.quote st 0 (Core.eval st [] identity) = identity)
        "a normal lambda changed under quotation");
  it "should ensure that case trees compute by constructor" (fun () ->
      let st = Core.create () in
      let _, zero, suc, plus = naturals st in
      let sum =
        Core.App
          (Core.App (Core.Def plus, numeral zero suc 2), numeral zero suc 3)
      in
      require
        (Core.quote st 0 (Core.eval st [] sum) = numeral zero suc 5)
        "two plus three is not five");
  it "should ensure that stuck applications stay neutral" (fun () ->
      let st = Core.create () in
      let nat, _, suc, plus = naturals st in
      ignore nat;
      (* x + one is blocked on the variable x; one + x reduces. *)
      let one = Core.App (Core.Con suc, Core.Con (suc - 1)) in
      let variable = Core.VRigid (0, []) in
      (match
         Core.eval st (cells [ variable ])
           (Core.App (Core.App (Core.Def plus, Core.Var 0), one))
       with
      | Core.VBlocked (id, _, blocker) ->
          equal_int ~expected:plus id;
          equal_int ~expected:Core.rigid blocker
      | _ -> fail "a match on a variable reduced");
      match
        Core.eval st (cells [ variable ])
          (Core.App (Core.App (Core.Def plus, one), Core.Var 0))
      with
      | Core.VCon (constructor, [ { Core.operand_raw = Core.VRigid (0, []) } ])
        ->
          equal_int ~expected:suc constructor
      | _ -> fail "a match on a constructor did not reduce");
  it "should ensure that literals and constructors are one representation"
    (fun () ->
      let st = Core.create () in
      let _, zero, suc, plus = naturals st in
      Core.bind_naturals st ~zero ~suc;
      let sum =
        Core.App
          (Core.App (Core.Def plus, Core.Lit (Core.Nat 2)), numeral zero suc 3)
      in
      require
        (Core.quote st 0 (Core.eval st [] sum) = Core.Lit (Core.Nat 5))
        "literal sum is not five";
      (match (Core.global st plus).Core.definition with
      | Core.Function fn -> fn.Core.builtin <- Some Core.Nat_plus
      | _ -> fail "not a function");
      let large =
        Core.App
          ( Core.App (Core.Def plus, Core.Lit (Core.Nat 1_000_000)),
            Core.Lit (Core.Nat 1_000_000) )
      in
      require
        (Core.quote st 0 (Core.eval st [] large) = Core.Lit (Core.Nat 2_000_000))
        "the literal fast path disagrees";
      require
        (Core.convertible st 0
           (Core.eval st [] (Core.Lit (Core.Nat 1)))
           (Core.eval st [] (numeral zero suc 1)))
        "a literal and its constructor form differ";
      let promoted =
        Core.eval st []
          (Core.App
             ( Core.App (Core.Def plus, Core.Lit (Core.Nat max_int)),
               Core.Lit (Core.Nat 1) ))
      in
      require
        (Core.convertible st 0 promoted
           (Core.VCon
              (suc, [ { Core.operand_raw = Core.VLit (Core.Nat max_int) } ])))
        "promotion lost the successor equation");
  it "should ensure that metavariables solve by pattern unification" (fun () ->
      let st = Core.create () in
      let meta = Core.fresh_meta st in
      (* ?m x =?= x → x under one variable gives ?m := λ x. x → x *)
      let variable = Core.VRigid (0, []) in
      let target =
        Core.eval st (cells [ variable ])
          (Core.Pi (Core.explicit "_", Core.Var 0, Core.Var 1))
      in
      Core.equate st 1
        (Core.VFlex (meta, [ Core.EApp { Core.operand_raw = variable } ]))
        target;
      require (Core.meta_solved st meta) "pattern equation was not solved";
      require
        (Core.quote st 0 (Core.eval st [] (Core.Meta meta))
        = Core.Lam
            ( Core.explicit "x",
              Core.Pi (Core.explicit "_", Core.Var 0, Core.Var 1) ))
        "wrong solution";
      raises ~expected:"mismatch"
        ~matches:(function Core.Mismatch -> true | _ -> false)
        (fun () ->
          Core.equate st 0 set_value
            (Core.eval st [] (Core.Def Core.level_type))));
  it "should ensure that blocked matches resume after a solution" (fun () ->
      let st = Core.create () in
      let _, zero, suc, plus = naturals st in
      let meta = Core.fresh_meta st in
      let blocked =
        Core.eval st []
          (Core.App (Core.App (Core.Def plus, Core.Meta meta), Core.Con zero))
      in
      (match blocked with
      | Core.VBlocked (_, _, blocker) -> equal_int ~expected:meta blocker
      | _ -> fail "a match on a metavariable was not blocked");
      Core.equate st 0
        (Core.VFlex (meta, []))
        (Core.eval st [] (numeral zero suc 1));
      require
        (Core.quote st 0 blocked = numeral zero suc 1)
        "the blocked match did not resume");
  it "should ensure that undecided equations are postponed, not guessed"
    (fun () ->
      let st = Core.create () in
      let meta = Core.fresh_meta st in
      (* ?m Set =?= Set is not a pattern: both λ _. Set and λ x. x solve it. *)
      Core.equate st 0
        (Core.VFlex (meta, [ Core.EApp { Core.operand_raw = set_value } ]))
        set_value;
      require
        (not (Core.meta_solved st meta))
        "a non-pattern equation was guessed";
      equal_int ~expected:1 (List.length (Core.postponed st));
      Core.equate st 0
        (Core.VFlex (meta, []))
        (Core.eval st [] (Core.Lam (Core.explicit "x", Core.Var 0)));
      require (Core.retry st = None) "the postponed equation failed";
      equal_int ~expected:0 (List.length (Core.postponed st)));
  it "should ensure that functions are equal up to eta" (fun () ->
      let st = Core.create () in
      let variable = Core.VRigid (0, []) in
      let expanded =
        Core.eval st (cells [ variable ])
          (Core.Lam (Core.explicit "x", Core.App (Core.Var 1, Core.Var 0)))
      in
      require
        (Core.convertible st 1 expanded variable)
        "eta expansion changed a function";
      require
        (not (Core.convertible st 2 variable (Core.VRigid (1, []))))
        "distinct variables were identified");
  it "should ensure that levels normalize as maxima" (fun () ->
      let st = Core.create () in
      let a = Core.VRigid (0, []) in
      let b = Core.VRigid (1, []) in
      let ( ||| ) = Core.level_maximum st in
      let suc = Core.level_successor st in
      require (Core.convertible st 2 (a ||| a) a) "⊔ is not idempotent";
      require (Core.convertible st 2 (a ||| b) (b ||| a)) "⊔ is not commutative";
      require
        (Core.convertible st 2 (suc (a ||| b)) (suc a ||| suc b))
        "suc does not distribute";
      require
        (Core.convertible st 2 (Core.zero_level ||| a) a)
        "lzero is not neutral";
      require
        (Core.convertible st 2 (a ||| suc a) (suc a))
        "a smaller offset survived";
      require
        (not (Core.convertible st 2 a (suc a)))
        "a level equals its successor";
      let meta = Core.fresh_meta st in
      let applied = Core.VFlex (meta, [ Core.EApp { Core.operand_raw = a } ]) in
      Core.equate st 2 (suc applied) (suc (suc a));
      require
        (Core.convertible st 2 applied (suc a))
        "a successor equation was not inverted");
  it "should ensure that dependent codomain levels live in Setω" (fun () ->
      let st = Core.create () in
      let level = Core.VDef (Core.level_type, []) in
      ignore level;
      (match
         Core.pi_sort st 0 (Core.VUniverse Core.zero_level)
           (Core.VUniverse (Core.VRigid (0, [])))
       with
      | Core.VOmega 0 -> ()
      | _ -> fail "a level-polymorphic function type has a finite level");
      match
        Core.pi_sort st 0 (Core.VUniverse Core.zero_level)
          (Core.VUniverse (Core.level_successor st Core.zero_level))
      with
      | Core.VUniverse result ->
          require
            (Core.convertible st 0 result
               (Core.level_successor st Core.zero_level))
            "wrong function sort"
      | _ -> fail "a small function type left the universe hierarchy");
  it "should ensure that display uses mixfix names" (fun () ->
      let st = Core.create () in
      let _, zero, suc, plus = naturals st in
      equal_string ~expected:"suc zero + x"
        (Core.print st [ "x" ]
           (Core.App
              ( Core.App (Core.Def plus, Core.App (Core.Con suc, Core.Con zero)),
                Core.Var 0 )));
      equal_string ~expected:"(A : Set₁) → A → Set"
        (Core.print st []
           (Core.Pi
              ( Core.explicit "A",
                Core.Sort
                  (Core.Universe
                     (Core.App
                        (Core.Def Core.level_suc, Core.Def Core.level_zero))),
                Core.Pi (Core.explicit "_", Core.Var 0, set) ))));
  it "should ensure that work and depth are bounded" (fun () ->
      let st = Core.create ~max_steps:3 () in
      let _, zero, suc, plus = naturals st in
      raises ~expected:"step budget"
        ~matches:(function
          | Core.Resource_exhausted Core.Steps -> true | _ -> false)
        (fun () ->
          ignore
            (Core.eval st []
               (Core.App
                  (Core.App (Core.Def plus, numeral zero suc 50), Core.Con zero))));
      let st = Core.create ~max_depth:8 () in
      let _, zero, suc, plus = naturals st in
      raises ~expected:"depth budget"
        ~matches:(function
          | Core.Resource_exhausted Core.Depth -> true | _ -> false)
        (fun () ->
          ignore
            (Core.eval st []
               (Core.App
                  (Core.App (Core.Def plus, numeral zero suc 50), Core.Con zero))));
      invalid_argument (fun () -> ignore (Core.create ~max_steps:(-1) ())))
