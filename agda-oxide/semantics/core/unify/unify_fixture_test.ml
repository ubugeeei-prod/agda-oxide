let raises, fail = Test.(raises, fail)
let cells values = List.map (fun value -> { Term.operand_raw = value }) values
let set = Term.Sort (Term.Universe (Term.Def Term.level_zero))
let set_value = Term.VSort (Term.VUniverse Term.zero_level)
let eval st env = Eval.eval st (cells env)
let variable level = Term.VRigid (level, [])

(* A balanced neutral tree of the given depth. Each copy shares its own
   subtrees, but two copies share nothing, so a structural comparison of
   two copies visits every path. Equal neighbors would be compared once. *)
let rec rigid_tree depth =
  if depth = 0 then Term.VRigid (0, [])
  else
    let child = { Term.operand_raw = rigid_tree (depth - 1) } in
    let between = { Term.operand_raw = Term.VRigid (0, []) } in
    Term.VRigid (1, [ Term.EApp child; Term.EApp between; Term.EApp child ])

(* The variable types of a comparison that never reaches a variable head. *)
let no_variable_type _ = fail "unexpected variable head"

let mismatch action =
  raises ~expected:"Term.Mismatch"
    ~matches:(function Term.Mismatch -> true | _ -> false)
    action

let record_fixture st ~name ~parameters type_ constructor_type fields =
  let add name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
  in
  let info =
    {
      Term.parameters;
      Term.indices = 0;
      Term.constructors = [||];
      Term.record = true;
      Term.eta = true;
      Term.projections = [||];
      Term.transport_parameters = [||];
      Term.irrelevant = [||];
      Term.positive = [||];
      Term.defined = false;
    }
  in
  let record = add name type_ (Term.Datatype info) in
  let constructor =
    add (name ^ ".make") (constructor_type record)
      (Term.Constructor
         {
           Term.datatype = record;
           Term.ordinal = 0;
           Term.parameters;
           Term.fields = List.length fields;
           Term.index_fields = None;
         })
  in
  info.Term.constructors <- [| constructor |];
  info.projections <-
    Array.of_list
      (List.map
         (fun (name, _, type_) -> add name (type_ record) Term.Axiom)
         fields);
  info.irrelevant <-
    Array.of_list (List.map (fun (_, irrelevant, _) -> irrelevant) fields);
  info.defined <- true;
  (record, constructor)

let pair_of st field =
  let arrow a b = Term.Pi (Term.explicit "x", a, b) in
  let slot name = (name, false, fun _ -> field) in
  let data, constructor =
    record_fixture st ~name:"Pair" ~parameters:0 set
      (fun data -> arrow field (arrow field (Term.Def data)))
      [ slot "fst"; slot "snd" ]
  in
  (Term.Def data, fun t -> Term.App (Term.App (Term.Con constructor, t), t))

let unit_record st =
  record_fixture st ~name:"Unit" ~parameters:0 set (fun id -> Term.Def id) []

(* A case function with one constructor case, [select chosen x = x]. *)
let selection ?(result_type = fun _ -> set) st =
  let add name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
  in
  let info =
    {
      Term.parameters = 0;
      Term.indices = 0;
      Term.constructors = [||];
      Term.record = false;
      Term.eta = false;
      Term.projections = [||];
      Term.transport_parameters = [||];
      Term.irrelevant = [||];
      Term.positive = [||];
      Term.defined = true;
    }
  in
  let data = add "Choice" set (Term.Datatype info) in
  let chosen =
    add "chosen" (Term.Def data)
      (Term.Constructor
         {
           Term.datatype = data;
           Term.ordinal = 0;
           Term.parameters = 0;
           Term.fields = 0;
           Term.index_fields = None;
         })
  in
  info.Term.constructors <- [| chosen |];
  let tree =
    Term.Bind
      (Term.Bind
         (Term.Split
            {
              slot = 0;
              data;
              branches = [: Some (0, Term.Body (Term.Var 0)) :];
              index_refinements = None;
            }))
  in
  let result = result_type data in
  let type_ =
    Term.Pi
      ( Term.explicit "choice",
        Term.Def data,
        Term.Pi (Term.explicit "x", result, result) )
  in
  let select =
    add "select" type_
      (Term.Function
         { Term.tree = Some tree; Term.constant = None; Term.builtin = None })
  in
  let call choice argument =
    eval st [ argument; choice ]
      (Term.App (Term.App (Term.Def select, Term.Var 1), Term.Var 0))
  in
  (call, Term.VCon (chosen, []))

let datatype_family st =
  let type_ =
    Term.Pi (Term.explicit "A", set, Term.Pi (Term.explicit "B", set, set))
  in
  Term.add_global st ~name:"Pair" ~type_ ~type_value:(eval st [] type_)
    (Term.Datatype
       {
         Term.parameters = 2;
         Term.indices = 0;
         Term.constructors = [||];
         Term.record = false;
         Term.eta = false;
         Term.projections = [||];
         Term.transport_parameters = [||];
         Term.irrelevant = [||];
         Term.positive = [||];
         Term.defined = true;
       })

let naturals st =
  let add name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
  in
  let info =
    {
      Term.parameters = 0;
      Term.indices = 0;
      Term.constructors = [||];
      Term.record = false;
      Term.eta = false;
      Term.projections = [||];
      Term.transport_parameters = [||];
      Term.irrelevant = [||];
      Term.positive = [||];
      Term.defined = true;
    }
  in
  let datatype = add "Nat" set (Term.Datatype info) in
  let nat = Term.Def datatype in
  let constructor name ordinal fields type_ =
    add name type_
      (Term.Constructor
         {
           Term.datatype;
           Term.ordinal;
           Term.parameters = 0;
           Term.fields;
           Term.index_fields = None;
         })
  in
  let zero = constructor "zero" 0 0 nat in
  let suc = constructor "suc" 1 1 (Term.Pi (Term.explicit "n", nat, nat)) in
  info.Term.constructors <- [| zero; suc |];
  Term.bind_naturals st ~zero ~suc;
  (datatype, zero, suc)

let addition st ~name ~builtin datatype suc =
  let nat = Term.Def datatype in
  let type_ =
    Term.Pi (Term.explicit "n", nat, Term.Pi (Term.explicit "m", nat, nat))
  in
  let fn = { Term.tree = None; Term.constant = None; Term.builtin } in
  let id =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
      (Term.Function fn)
  in
  let recursive_call =
    Term.App (Term.App (Term.Def id, Term.Var 0), Term.Var 1)
  in
  fn.Term.tree <-
    Some
      (Term.Bind
         (Term.Bind
            (Term.Split
               {
                 slot = 0;
                 data = datatype;
                 branches =
                   [:
                     Some (0, Term.Body (Term.Var 0));
                     Some
                       (1, Term.Body (Term.App (Term.Con suc, recursive_call)));
                   :];
                 index_refinements = None;
               })));
  fun left right ->
    eval st [ right; left ]
      (Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0))

let literal_cases st datatype cases fallback =
  let nat = Term.Def datatype in
  let type_ =
    Term.Pi
      (Term.explicit "choice", nat, Term.Pi (Term.explicit "input", nat, nat))
  in
  let tree =
    Term.Bind (Term.Bind (Term.Split_literal { slot = 0; cases; fallback }))
  in
  let id =
    Term.add_global st ~name:"literalCases" ~type_
      ~type_value:(eval st [] type_)
      (Term.Function
         { Term.tree = Some tree; Term.constant = None; Term.builtin = None })
  in
  fun choice input ->
    eval st [ input; choice ]
      (Term.App (Term.App (Term.Def id, Term.Var 1), Term.Var 0))

(* A record with eta and two fields; the second is irrelevant when asked. *)
let pair st ~irrelevant =
  let add name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(Eval.eval st [] type_)
      definition
  in
  let record =
    add "Pair" set
      (Term.Datatype
         {
           Term.parameters = 0;
           Term.indices = 0;
           Term.constructors = [||];
           Term.record = true;
           Term.eta = true;
           Term.projections = [||];
           Term.transport_parameters = [||];
           Term.irrelevant = [||];
           Term.positive = [||];
           Term.defined = false;
         })
  in
  let constructor =
    add "_,_"
      (Term.Pi
         ( Term.explicit "a",
           set,
           Term.Pi (Term.explicit "b", set, Term.Def record) ))
      (Term.Constructor
         {
           Term.datatype = record;
           Term.ordinal = 0;
           Term.parameters = 0;
           Term.fields = 2;
           Term.index_fields = None;
         })
  in
  let projection name =
    add name
      (Term.Pi (Term.explicit "p", Term.Def record, set))
      (Term.Function
         { Term.tree = None; Term.constant = None; Term.builtin = None })
  in
  let first = projection "fst" in
  let second = projection "snd" in
  (match (Term.global st record).Term.definition with
  | Term.Datatype info ->
      info.Term.constructors <- [| constructor |];
      info.projections <- [| first; second |];
      if irrelevant then info.irrelevant <- [| false; true |];
      info.defined <- true
  | _ -> fail "not a datatype");
  (constructor, first, second)

(* Upstream [checkInjectivity] and [useInjectivity] on case trees: a
   function over naturals into an enumeration [a | b | c]. *)
let enumeration st =
  let add name type_ definition =
    Term.add_global st ~name ~type_ ~type_value:(eval st [] type_) definition
  in
  let info =
    {
      Term.parameters = 0;
      Term.indices = 0;
      Term.constructors = [||];
      Term.record = false;
      Term.eta = false;
      Term.projections = [||];
      Term.transport_parameters = [||];
      Term.irrelevant = [||];
      Term.positive = [||];
      Term.defined = true;
    }
  in
  let data = add "Three" set (Term.Datatype info) in
  let constructor ordinal name =
    add name (Term.Def data)
      (Term.Constructor
         {
           Term.datatype = data;
           Term.ordinal;
           Term.parameters = 0;
           Term.fields = 0;
           Term.index_fields = None;
         })
  in
  info.Term.constructors <-
    [| constructor 0 "a"; constructor 1 "b"; constructor 2 "c" |];
  (data, info.constructors)

let function_of st name type_ tree =
  Term.add_global st ~name ~type_ ~type_value:(eval st [] type_)
    (Term.Function
       { Term.tree = Some tree; Term.constant = None; Term.builtin = None })

let on_nat nat ?(index_refinements = None) zero successor =
  Term.Bind
    (Term.Split
       {
         slot = 0;
         data = nat;
         branches = [: Some (0, zero); Some (1, successor) :];
         index_refinements;
       })

(* The interval's endpoints and De Morgan operations, as
   Agda.Primitive.Cubical declares them. Conversion ignores their types. *)
let interval st =
  let add name definition =
    Term.add_global st ~name ~type_:set ~type_value:set_value
      (Term.Primitive definition)
  in
  let zero = add "i0" Term.Interval_zero and one = add "i1" Term.Interval_one in
  let min = add "primIMin" Term.Interval_min in
  let max = add "primIMax" Term.Interval_max in
  let negation =
    add "primINeg"
      (Term.Interval_negation { Term.zero; Term.one; Term.min; Term.max })
  in
  let call id arguments = Eval.apply_global st id arguments in
  ( Term.VDef (zero, []),
    Term.VDef (one, []),
    (fun left right -> call min [ left; right ]),
    (fun left right -> call max [ left; right ]),
    fun operand -> call negation [ operand ] )
