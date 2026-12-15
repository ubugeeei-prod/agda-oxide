let describe, assert_eq, require, fail =
  Test.(describe, assert_eq, require, fail)

let () =
  describe "Erase" @@ fun it ->
  let checked source =
    match Check.run ~path:"sample.agda" (Source.of_string source) with
    | Ok checked -> checked
    | Error (error : Check.diagnostic) -> fail error.message
  in
  let lower ?roots ?foreign source =
    match
      Erase.lower ?roots ?foreign (checked source) ~module_name:"sample"
    with
    | Ok program -> program
    | Error message -> fail message
  in
  let refused ?foreign source =
    match Erase.lower ?foreign (checked source) ~module_name:"sample" with
    | Ok _ -> fail "expected a refusal"
    | Error message -> message
  in
  let definition program name =
    match
      List.find_opt
        (fun (d : Erase.definition) ->
          String.equal d.agda_name ("sample." ^ name))
        (Erase.definitions program)
    with
    | Some d -> d
    | None -> fail ("no definition " ^ name)
  in
  let header =
    "module sample where\n\
     open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)\n"
  in
  it "should drop type arguments from definitions and calls" (fun () ->
      let program =
        lower
          (header
         ^ "id : {A : Set} → A → A\nid x = x\nuse : Nat → Nat\nuse n = id n\n")
      in
      assert_eq ~expected:1 (List.length (definition program "id").parameters);
      match (definition program "use").body with
      | Erase.Return (Erase.Call (_, [ Erase.Local _ ])) -> ()
      | _ -> fail "expected a call with the natural argument only");
  it "should erase a point-free definition at its named function type"
    (fun () ->
      let program =
        lower ~roots:[ "main" ]
          (header
         ^ {|Word : Set
Word = Nat

Operation : Set
Operation = Word → Word

Entry : Set
Entry = Operation

main : Entry
main = suc
|}
          )
      in
      let main = definition program "main" in
      (match (main.parameters, main.body) with
      | ( [ argument ],
          Erase.Return
            (Erase.Construct (Erase.Natural_suc, [ Erase.Local local ])) ) ->
          assert_eq ~expected:argument local
      | _ -> fail "expected the successor to take a natural argument");
      let exported = List.hd (Erase.exports program) in
      assert_eq
        ~expected:(Erase.Ty_function ([ Erase.Ty_natural ], Erase.Ty_natural))
        exported.ty);
  it "should pass the argument of a point-free applied signature" (fun () ->
      let program =
        lower ~roots:[ "main" ]
          (header
         ^ {|Unary : Set → Set → Set
Unary A B = A → B

main : Unary Nat Nat
main = suc
|}
          )
      in
      let main = definition program "main" in
      (match (main.parameters, main.body) with
      | ( [ argument ],
          Erase.Return
            (Erase.Construct (Erase.Natural_suc, [ Erase.Local local ])) ) ->
          assert_eq ~expected:argument local
      | _ -> fail "expected the successor to take a natural argument");
      let exported = List.hd (Erase.exports program) in
      assert_eq
        ~expected:(Erase.Ty_function ([ Erase.Ty_natural ], Erase.Ty_natural))
        exported.ty);
  it "should keep a scalar after an exhausted telescope probe" (fun () ->
      let program =
        lower ~roots:[ "main" ]
          (header
         ^ {|Iterate : Nat → Set → Set
Iterate zero A = A
Iterate (suc n) A = Iterate n A

main : Iterate 2048 Nat
main = 5
|}
          )
      in
      let main = definition program "main" in
      assert_eq ~expected:[] main.parameters;
      assert_eq ~expected:(Erase.Return (Erase.Literal (Erase.Natural "5")))
        main.body);
  it "should erase the type of a generalized variable" (fun () ->
      let program =
        lower ~roots:[ "count" ]
          (header
         ^ "open import Agda.Builtin.List using (List; []; _∷_)\n\
            variable A : Set\n\
            count : List A → Nat\n\
            count [] = 0\n\
            count (_ ∷ xs) = suc (count xs)\n")
      in
      assert_eq ~expected:1
        (List.length (definition program "count").parameters));
  it "should erase a datatype that no code inspects, and keep one that is"
    (fun () ->
      let program =
        lower ~roots:[ "use" ]
          (header
         ^ "data _≤_ : Nat → Nat → Set where\n\
           \  z≤n : ∀ {n} → zero ≤ n\n\
           \  s≤s : ∀ {m n} → m ≤ n → suc m ≤ suc n\n\
            data Tag : Set where\n\
           \  left right : Tag\n\
            pick : Tag → Nat → Nat\n\
            pick left n = n\n\
            pick right n = suc n\n\
            bounded : (n : Nat) → zero ≤ n → Tag → Nat\n\
            bounded n p t = pick t n\n\
            use : Nat\n\
            use = bounded 3 z≤n right\n")
      in
      (* The bound is never matched, so it is not passed; the tag is. *)
      assert_eq ~expected:2
        (List.length (definition program "bounded").parameters));
  it "should not compile a function whose result is a proof" (fun () ->
      let program =
        lower ~roots:[ "use" ]
          (header
         ^ "open import Agda.Builtin.Equality using (_≡_; refl)\n\
            lemma : (n : Nat) → n + 0 ≡ n + 0\n\
            lemma n = refl\n\
            use : Nat → Nat\n\
            use n with lemma n\n\
            ... | refl = n\n")
      in
      require
        (List.for_all
           (fun (d : Erase.definition) -> d.agda_name <> "sample.lemma")
           (Erase.definitions program))
        "the proof is not compiled");
  it "should keep a natural split with its datatype and bind the predecessor"
    (fun () ->
      let program =
        lower (header ^ "pred : Nat → Nat\npred zero = zero\npred (suc n) = n\n")
      in
      match (definition program "pred").body with
      | Erase.Switch
          {
            kind = Erase.Natural_switch;
            arms =
              [
                { tag = 0; binds = []; _ };
                { tag = 1; binds = [ (_, "pred") ]; _ };
              ];
            default = None;
            _;
          } ->
          ()
      | _ -> fail "expected a two-armed natural switch");
  it "should mark absent constructors and absurd leaves unreachable" (fun () ->
      let program =
        lower
          (header
         ^ "data Three : Set where\n\
           \  one two three : Three\n\
            data Is-one : Three → Set where\n\
           \  yes : Nat → Is-one one\n\
            pick : Is-one one → Nat\n\
            pick (yes n) = n\n\
            never : Is-one two → Nat\n\
            never ()\n")
      in
      let rec switches = function
        | Erase.Switch { kind = Erase.Tagged_switch; arms; default; _ } ->
            (List.map (fun (arm : Erase.arm) -> arm.tag) arms, default)
            :: List.concat_map (fun (arm : Erase.arm) -> switches arm.body) arms
        | Erase.Let (_, _, rest) -> switches rest
        | _ -> []
      in
      (* A family with one constructor tests nothing; an absurd clause has
         no arm at all. *)
      assert_eq
        ~expected:[ ([ 0 ], None) ]
        (switches (definition program "pick").body);
      assert_eq
        ~expected:[ ([], Some Erase.Unreachable) ]
        (switches (definition program "never").body));
  it
    "should lower builtin addition to a primitive and a self tail call to a \
     loop" (fun () ->
      let program =
        lower
          (header
         ^ "sum : Nat → Nat → Nat\n\
            sum zero acc = acc\n\
            sum (suc n) acc = sum n (acc + suc n)\n")
      in
      let d = definition program "sum" in
      require d.loops "the definition loops";
      match d.body with
      | Erase.Switch
          {
            arms =
              [
                _;
                {
                  body = Erase.Again [ _; Erase.Primitive (Erase.Nat_add, _) ];
                  _;
                };
              ];
            _;
          } ->
          ()
      | _ -> fail "expected Again with an addition");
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
  it "should select one branch of if_then_else_ without computing the other"
    (fun () ->
      let program =
        lower
          (header
         ^ "open import Agda.Builtin.Bool using (Bool; true; false)\n\
            if_then_else_ : {A : Set} → Bool → A → A → A\n\
            if true then x else _ = x\n\
            if false then _ else y = y\n\
            pick : Bool → Nat → Nat\n\
            pick b n = if b then n + 1 else n\n")
      in
      match (definition program "pick").body with
      | Erase.Return
          (Erase.If
            ( Erase.Local _,
              Erase.Primitive (Erase.Nat_add, _),
              Erase.Local _,
              written )) ->
          (* The type argument is the first of if_then_else_'s four. *)
          assert_eq
            ~expected:{ Erase.condition = 1; if_true = 2; if_false = 3 }
            written
      | _ -> fail "expected a lazy conditional");
  it "should give constructors their datatype and retained fields" (fun () ->
      let program =
        lower
          "module sample where\n\
           open import Agda.Builtin.Equality using (_≡_; refl)\n\
           data Box (A : Set) : Set where\n\
          \  box : (x : A) → x ≡ x → Box A\n\
           wrap : {A : Set} → A → Box A\n\
           wrap x = box x refl\n"
      in
      match (definition program "wrap").body with
      | Erase.Return
          (Erase.Construct
            (Erase.Tagged { tag = 0; fields = 1; _ }, [ Erase.Local _ ])) ->
          ()
      | _ -> fail "expected a constructor with one retained field");
  it "should refuse a postulate without a binding and accept one with it"
    (fun () ->
      let source =
        header ^ "postulate shout : Nat → Nat\nloud : Nat\nloud = shout 1\n"
      in
      assert_eq
        ~expected:"the postulate sample.shout has no {-# COMPILE JS #-} binding"
        (refused source);
      let foreign =
        {
          Erase.bindings = [ { agda_name = "sample.shout"; code = "n => n" } ];
          blocks = [];
        }
      in
      assert_eq ~expected:[ "sample.shout" ]
        (Erase.trusted (lower ~foreign source)));
  it "should refuse a binding that would replace a checked definition"
    (fun () ->
      let foreign =
        {
          Erase.bindings = [ { agda_name = "sample.one"; code = "2n" } ];
          blocks = [];
        }
      in
      assert_eq ~expected:"COMPILE JS may bind only a postulate, not sample.one"
        (refused ~foreign (header ^ "one : Nat\none = 1\n")));
  it "should read JavaScript pragmas and ignore other backends" (fun () ->
      match
        Erase.foreign_pragmas ~module_name:"m" ~path:"m.agda"
          (Source.of_string
             "module m where\n\
              {-# FOREIGN JS import { x } from \"y\"; #-}\n\
              {-# COMPILE GHC f = id #-}\n\
              {-# COMPILE JS f = a => a #-}\n\
              {-# COMPILE JS _>>=_ = m => k => k(m) #-}\n")
      with
      | Ok foreign ->
          assert_eq
            ~expected:[ ("m.f", "a => a"); ("m._>>=_", "m => k => k(m)") ]
            (List.map
               (fun (b : Erase.binding) -> (b.agda_name, b.code))
               foreign.bindings);
          assert_eq ~expected:[ "import { x } from \"y\";" ] foreign.blocks
      | Error message -> fail message);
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
           (Erase.string_fold ~nil:1 ~cons:0 (definition program "total"))));
  it "should read the pragmas of the backend it is asked for" (fun () ->
      match
        Erase.foreign_pragmas ~backend:"WASM" ~module_name:"m" ~path:"m.agda"
          (Source.of_string
             "module m where\n\
              {-# COMPILE JS f = a => a #-}\n\
              {-# COMPILE WASM f = identity #-}\n")
      with
      | Ok foreign ->
          assert_eq
            ~expected:[ ("m.f", "identity") ]
            (List.map
               (fun (b : Erase.binding) -> (b.agda_name, b.code))
               foreign.bindings)
      | Error message -> fail message);
  it "should export top-level definitions but not with-functions" (fun () ->
      let source =
        header
        ^ "open import Agda.Builtin.Bool using (Bool; true; false)\n\
           f : Bool → Nat\n\
           f b with b\n\
           ... | true = 1\n\
           ... | false = 0\n"
      in
      assert_eq ~expected:[ "f" ]
        (Erase.top_level_names (checked source) ~module_name:"sample"))
