module Support = Erase_support_test

let describe = Test.describe
let assert_eq, require, fail = Test.(assert_eq, require, fail)

let run () =
  describe "erased closures and string folds" @@ fun it ->
  let lower, definition, header = Support.(lower, definition, header) in
  it "should lift every lambda to a closure of a first-order definition"
    (fun () ->
      let program =
        Erase.lift
        @@ lower
             (header
            ^ "map : (Nat → Nat) → Nat → Nat\n\
               map f n = f n\n\
               shift : Nat → Nat → Nat\n\
               shift k n = map (λ m → m + k) n\n")
      in
      let rec lambdas (e : Erase.expr) =
        match e with
        | Erase.Lambda _ -> true
        | Erase.Call (_, args)
        | Erase.Construct (_, args)
        | Erase.Primitive (_, args)
        | Erase.Closure (_, args) ->
            List.exists lambdas args
        | Erase.Apply (fn, args) -> lambdas fn || List.exists lambdas args
        | Erase.Field (e, _, _) -> lambdas e
        | Erase.Lazy_record (_, values) -> Array.exists lambdas values
        | _ -> false
      in
      let rec any (s : Erase.stmt) =
        match s with
        | Erase.Return e -> lambdas e
        | Erase.Let (_, e, rest) -> lambdas e || any rest
        | Erase.Switch { arms; default; _ } ->
            List.exists (fun (arm : Erase.arm) -> any arm.body) arms
            || Option.fold ~none:false ~some:any default
        | Erase.Literal_switch { arms; default; _ } ->
            List.exists (fun (_, body) -> any body) arms || any default
        | Erase.Again args -> List.exists lambdas args
        | Erase.Unreachable -> false
      in
      require
        (not
           (List.exists
              (fun (d : Erase.definition) -> any d.body)
              (Erase.definitions program)))
        "no lambda remains";
      let shift = definition program "shift" in
      let lifted = definition program "shift-λ1" in
      match (shift.parameters, shift.body, lifted.parameters) with
      | ( [ k; n ],
          Erase.Return
            (Erase.Call
              ( _,
                [ Erase.Closure (id, [ Erase.Local captured ]); Erase.Local n' ]
              )),
          [ k'; _ ] )
        when id = lifted.id && captured = k && k' = k && n' = n ->
          ()
      | _ -> fail "expected a closure capturing k");
  it "should find folds that consume a list of characters front to back"
    (fun () ->
      let program =
        lower
          (header
         ^ "open import Agda.Builtin.Char using (Char; primCharToNat)\n\
            open import Agda.Builtin.List using (List; []; _∷_)\n\
            total : List Char → Nat → Nat\n\
            total [] n = n\n\
            total (c ∷ cs) n = total cs (primCharToNat c + n)\n\
            len : List Char → Nat\n\
            len [] = 0\n\
            len (c ∷ cs) = suc (len cs)\n\
            twice : List Char → Nat → Nat\n\
            twice [] n = n\n\
            twice (c ∷ cs) n = twice cs (total cs n)\n")
      in
      let fold name =
        Option.is_some
          (Erase.string_fold ~nil:0 ~cons:1 (definition program name))
      in
      assert_eq ~expected:true (fold "total");
      (* Not a tail call, and the rest used twice. *)
      assert_eq ~expected:false (fold "len");
      assert_eq ~expected:false (fold "twice");
      (* Other constructor tags are another datatype. *)
      assert_eq ~expected:false
        (Option.is_some
           (Erase.string_fold ~nil:1 ~cons:0 (definition program "total"))))
