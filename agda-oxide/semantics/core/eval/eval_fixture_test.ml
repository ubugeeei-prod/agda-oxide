(* Shared constructors and operations for the evaluator suites. *)
let fail, raises = Test.(fail, raises)
let cells values = List.map (fun value -> { Term.operand_raw = value }) values
let set = Term.Sort (Term.Universe (Term.Def Term.level_zero))

let add st name type_ definition =
  Term.add_global st ~name ~type_ ~type_value:(Eval.eval st [] type_) definition

let datatype ?(record = false) ?(eta = false) ?(parameters = 0) () =
  Term.Datatype
    {
      Term.parameters;
      Term.indices = 0;
      Term.constructors = [||];
      Term.record;
      Term.eta;
      Term.projections = [||];
      Term.transport_parameters = [||];
      Term.irrelevant = [||];
      Term.positive = [||];
      Term.defined = false;
    }

let complete st data constructors projections =
  match (Term.global st data).Term.definition with
  | Term.Datatype info ->
      info.Term.constructors <- constructors;
      info.projections <- projections;
      info.defined <- true
  | _ -> fail "not a datatype"

let install st id tree =
  match (Term.global st id).Term.definition with
  | Term.Function fn -> fn.Term.tree <- Some tree
  | _ -> fail "not a function"

let function_ () =
  Term.Function { Term.tree = None; Term.constant = None; Term.builtin = None }

(* ℕ with zero and suc, and addition by cases on its first argument. *)
let naturals st =
  let nat = add st "ℕ" set (datatype ()) in
  let zero =
    add st "zero" (Term.Def nat)
      (Term.Constructor
         {
           Term.datatype = nat;
           Term.ordinal = 0;
           Term.parameters = 0;
           Term.fields = 0;
           Term.index_fields = None;
         })
  in
  let suc =
    add st "suc"
      (Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat))
      (Term.Constructor
         {
           Term.datatype = nat;
           Term.ordinal = 1;
           Term.parameters = 0;
           Term.fields = 1;
           Term.index_fields = None;
         })
  in
  complete st nat [| zero; suc |] [||];
  let plus =
    add st "_+_"
      (Term.Pi
         ( Term.explicit "m",
           Term.Def nat,
           Term.Pi (Term.explicit "n", Term.Def nat, Term.Def nat) ))
      (function_ ())
  in
  install st plus
    (Term.Bind
       (Term.Bind
          (Term.Split
             {
               slot = 0;
               data = nat;
               index_refinements = None;
               branches =
                 [:
                   Some (0, Term.Body (Term.Var 0));
                   Some
                     ( 1,
                       Term.Body
                         (Term.App
                            ( Term.Con suc,
                              Term.App
                                ( Term.App (Term.Def plus, Term.Var 0),
                                  Term.Var 1 ) )) );
                 :];
             })));
  (nat, zero, suc, plus)

let rec numeral zero suc count =
  if count = 0 then Term.Con zero
  else Term.App (Term.Con suc, numeral zero suc (count - 1))

let normal st term = Eval.quote st 0 (Eval.eval st [] term)

let booleans st =
  let bool = add st "Bool" set (datatype ()) in
  let constructor name ordinal =
    add st name (Term.Def bool)
      (Term.Constructor
         {
           Term.datatype = bool;
           Term.ordinal;
           Term.parameters = 0;
           Term.fields = 0;
           Term.index_fields = None;
         })
  in
  let true_ = constructor "true" 0 in
  let false_ = constructor "false" 1 in
  complete st bool [| true_; false_ |] [||];
  (bool, true_, false_)

let text_primitive st name operation =
  Term.Def (add st name set (Term.Primitive (Term.Text_operation operation)))

let strict_call id input continuation =
  List.fold_left
    (fun fn argument -> Term.App (fn, argument))
    (Term.Def id)
    [
      Term.Def Term.level_zero;
      Term.Def Term.level_zero;
      set;
      set;
      input;
      continuation;
    ]

let exhausts_steps action =
  raises ~expected:"step budget"
    ~matches:(function
      | Term.Resource_exhausted Term.Steps -> true | _ -> false)
    action

(* The two references to each child occur in different argument
   positions, so reading the whole family expands the tree. *)
let shared_tree st pair =
  let combine = add st "combine" set (function_ ()) in
  install st combine
    (Term.Bind
       (Term.Bind
          (Term.Body
             (Term.App (Term.App (Term.Con pair, Term.Var 1), Term.Var 0)))));
  let rec tree = function
    | 0 -> Term.Var 1
    | n ->
        let child = tree (n - 1) in
        Term.App
          ( Term.App (Term.Def combine, child),
            Term.App (Term.App (Term.Con pair, Term.Var 1), child) )
  in
  tree

let transport_fixture st =
  let interval = add st "I" set (Term.Primitive Term.Interval_type) in
  let zero =
    add st "i0" (Term.Def interval) (Term.Primitive Term.Interval_zero)
  in
  let one =
    add st "i1" (Term.Def interval) (Term.Primitive Term.Interval_one)
  in
  let min = add st "min" set (Term.Primitive Term.Interval_min) in
  let max = add st "max" set (Term.Primitive Term.Interval_max) in
  let endpoints = { Term.zero; Term.one; Term.min; Term.max } in
  let negation =
    add st "neg" set (Term.Primitive (Term.Interval_negation endpoints))
  in
  let names = { Term.interval; Term.endpoints; Term.negation } in
  let transp =
    add st "transp" set (Term.Primitive (Term.Kan (Term.Transport, names)))
  in
  (names, transp)

let glue_fixture st =
  let a = add st "A" set (datatype ()) in
  complete st a [||] [||];
  let sigma = add st "Pair" set (datatype ~record:true ()) in
  let ctor =
    add st "pair" set
      (Term.Constructor
         {
           Term.datatype = sigma;
           ordinal = 0;
           parameters = 0;
           fields = 2;
           index_fields = None;
         })
  in
  let fst = add st "fst" set (function_ ()) in
  let snd = add st "snd" set Term.Axiom in
  complete st sigma [| ctor |] [| fst; snd |];
  let equiv_fun = add st "forward" set (function_ ()) in
  let kit =
    {
      Term.equiv_fun;
      fst;
      snd;
      proof = fst;
      centre = fst;
      uniform_paths = Some snd;
    }
  in
  (a, ctor, kit)
