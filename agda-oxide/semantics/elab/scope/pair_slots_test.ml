(* A context [x y z] with an eta pair. Each case refines [z] and checks the
   arguments of the metavariables made there. *)

let assert_eq = Test.assert_eq

type fixture = {
  core : Term.t;
  ctx : Context.t;
  first : int;
  second : int;
  data : int;
  pair : int;  (** the constructor *)
  literal : int;  (** a nullary constructor *)
}

let x, y, z = Term.(Var 2, Var 1, Var 0)
let x_slot, y_slot, z_slot = (0, 1, 2)
let rigid slot spine = Term.VRigid (slot, spine)
let operand value = { Term.operand_raw = value }

let fixture ~three ~set =
  let core = Term.create () in
  let ctx : Context.t = three core in
  let add name definition =
    Term.add_global core ~name
      ~type_:(Term.Sort (Term.Universe (Term.Def Term.level_zero)))
      ~type_value:set definition
  in
  let add_constructor name data fields =
    let id =
      add name
        (Term.Constructor
           {
             datatype = data;
             ordinal = 0;
             parameters = 0;
             fields;
             index_fields = None;
           })
    in
    (Term.datatype_info core data).constructors <- [| id |];
    id
  in
  let first = add "first" Term.Axiom in
  let second = add "second" Term.Axiom in
  let record =
    {
      Term.parameters = 0;
      indices = 0;
      constructors = [||];
      record = true;
      eta = true;
      projections = [| first; second |];
      transport_parameters = [||];
      irrelevant = [| false; false |];
      positive = [||];
      defined = true;
    }
  in
  let data = add "Pair" (Term.Datatype record) in
  let pair = add_constructor "pair" data 2 in
  let unit =
    add "Unit"
      (Term.Datatype
         {
           record with
           record = false;
           eta = false;
           projections = [||];
           irrelevant = [||];
         })
  in
  let literal = add_constructor "tt" unit 0 in
  { core; ctx; first; second; data; pair; literal }

(* {2 Values and terms} *)

(* Operands are listed with the last field first. *)
let pack t head tail = Term.VCon (t.pair, [ operand tail; operand head ])

(* The spine of [count] tails. *)
let tails t count = List.init count (fun _ -> Term.EProj (1, t.second))

(* The head of [slot] after [count] tails. *)
let head_of t ?(tails_first = 0) slot =
  rigid slot (Term.EProj (0, t.first) :: tails t tails_first)

let head t term = Term.Proj (term, 0, t.first)

let rec tail t count term =
  if count = 0 then term else Term.Proj (tail t (count - 1) term, 1, t.second)

(* {2 Contexts and checks} *)

(* The context with [value] for [z]. A hidden slot is no argument. *)
let refine t ?(hidden = []) value =
  let env = operand value :: List.tl t.ctx.env in
  let bound =
    List.map (fun slot -> not (List.mem slot hidden)) [ z_slot; y_slot; x_slot ]
  in
  { t.ctx with env; bound }

let apply id arguments =
  List.fold_left
    (fun fn argument -> Term.App (fn, argument))
    (Term.Meta id) arguments

(* An existing metavariable takes every bound slot, whatever [ctx] holds. A
   new one takes [fresh], the same by default, and a new typed one [typed]. *)
let check t (ctx : Context.t) ?fresh typed =
  let slots =
    List.mapi (fun index bound -> (Term.Var index, bound)) ctx.bound
    |> List.filter snd |> List.rev_map fst
  in
  let id = Term.meta_count t.core in
  let ordinary = apply id slots in
  assert_eq ~expected:ordinary (Context.meta_term ctx id);
  assert_eq
    ~expected:(apply id (Option.value fresh ~default:slots))
    (Context.fresh_meta t.core ctx);
  assert_eq
    ~expected:(apply (id + 1) typed)
    (Context.fresh_typed_meta t.core ctx)

let register ~three ~set it =
  it "should split only an eta pair of relevant fields" (fun () ->
      let t = fixture ~three ~set in
      let info = Term.datatype_info t.core t.data in
      let split expected =
        let value =
          pack t (Term.VCon (t.literal, [])) (rigid z_slot (tails t 1))
        in
        check t (refine t value) [ x; y; (if expected then tail t 1 z else z) ]
      in
      split true;
      info.eta <- false;
      split false;
      info.eta <- true;
      info.irrelevant.(0) <- true;
      split false;
      info.irrelevant.(0) <- false;
      info.irrelevant.(1) <- true;
      split false;
      info.irrelevant.(1) <- false;
      split true;
      t.core.operand_capture <-
        Some
          {
            Term.quotation = Term.erased;
            omega_quotation = None;
            return = None;
            operands = [||];
            next_operand = 0;
          };
      split false);
  it "should require an argument for the exact shared head" (fun () ->
      let t = fixture ~three ~set in
      let shared ?(source = x_slot) ?(slot = z_slot) ?(p = t.first)
          ?(q = t.second) ?(bound = true) ?(expose = true) split =
        let original =
          if expose then pack t (head_of t x_slot) (Term.VDef (t.second, []))
          else rigid x_slot []
        in
        let refined =
          pack t
            (rigid source [ Term.EProj (0, p) ])
            (rigid slot [ Term.EProj (1, q) ])
        in
        let ctx = refine t ~hidden:(if bound then [] else [ x_slot ]) refined in
        let ctx =
          {
            ctx with
            env = List.map operand [ refined; rigid y_slot []; original ];
          }
        in
        let supplied =
          if not bound then [ y ] else [ (if expose then head t x else x); y ]
        in
        check t ctx ~fresh:(supplied @ [ z ])
          (supplied @ [ (if split then tail t 1 z else z) ])
      in
      shared true;
      shared ~source:y_slot false;
      shared ~source:z_slot false;
      shared ~slot:y_slot false;
      shared ~p:t.second false;
      shared ~q:t.first false;
      shared ~bound:false false;
      shared ~expose:false false)
