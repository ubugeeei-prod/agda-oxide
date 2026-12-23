(* The patterns of a reflected clause as written ones. A pattern variable is
   an index into the clause's telescope and binds the name given there. *)

module Values = Reflection_values

(* The constructors of Agda's reflected [Pattern]. *)
type constructors = {
  con : int;
  dot : int;
  var : int;
  lit : int;
  proj : int;
  absurd : int;
}

let constructors e token =
  let need = Values.need e token in
  let con = need "AGDAPATCON" in
  let dot = need "AGDAPATDOT" in
  let var = need "AGDAPATVAR" in
  let lit = need "AGDAPATLIT" in
  let proj = need "AGDAPATPROJ" in
  let absurd = need "AGDAPATABSURD" in
  { con; dot; var; lit; proj; absurd }

(* The patterns of one clause: the names of its telescope, outermost first,
   which of them a pattern has bound, and how a dot pattern's term is
   checked. *)
type reader = {
  constructors : constructors;
  names : string array;
  bound : bool array;
  generated : Term.value -> Parse.expr;
}

let reader (r : Tc_run.t) names ~generated =
  {
    constructors = constructors r.e r.token;
    names;
    bound = Array.make (Array.length names) false;
    generated;
  }

let variable (r : Tc_run.t) reader index =
  let count = Array.length reader.names in
  if index >= count then
    Session.unsupported r.e r.token
      "a pattern variable outside the clause telescope";
  let position = count - 1 - index in
  reader.bound.(position) <- true;
  reader.names.(position)

(* A numeral pattern is built from constructors, so its size is bounded. *)
let largest_numeral = 256

let numeral token ~zero ~suc number =
  let rec build count =
    if count = 0 then Session.P_con ([ zero ], [], token)
    else
      let predecessor : Session.arg_pattern =
        {
          visibility = Term.Explicit;
          argument = None;
          pattern = build (count - 1);
          origin = token;
        }
      in
      Session.P_con ([ suc ], [ predecessor ], token)
  in
  build number

let literal (r : Tc_run.t) value =
  let e = r.e and kit = r.kit in
  let refuse () = Session.unsupported e r.token "this literal pattern" in
  match Values.view r value with
  | Term.VCon (id, [ content ]) -> (
      match Values.view r (Values.operand r content) with
      | Term.VLit (Term.Nat number) when id = kit.literal_nat -> (
          match (Session.builtin e "ZERO", Session.builtin e "SUC") with
          | Some zero, Some suc when number <= largest_numeral ->
              numeral r.token ~zero ~suc number
          | _ -> refuse ())
      | Term.VLit ((Term.Text _ | Term.Character _ | Term.Name _) as literal)
        when id = kit.literal_string || id = kit.literal_char
             || id = kit.literal_name ->
          Session.P_literal (literal, r.token)
      | _ -> refuse ())
  | value -> Values.non_canonical r ~value "literal"

let rec pattern (r : Tc_run.t) reader value =
  let tags = reader.constructors in
  Term.tick r.e.core;
  match Values.view r value with
  | Term.VCon (id, [ name; arguments ]) when id = tags.con -> (
      let name = Values.operand r name in
      let arguments = Values.operand r arguments in
      let constructor = Values.name r name in
      match (Term.global r.e.core constructor).definition with
      | Term.Constructor _ ->
          let arguments =
            List.map (argument r reader) (Values.items r arguments)
          in
          Session.P_con ([ constructor ], arguments, r.token)
      | _ ->
          raise (Tc_run.Failed "con applied to a name that is no constructor"))
  | Term.VCon (id, [ term ]) when id = tags.dot ->
      Session.P_dot (reader.generated (Values.operand r term))
  | Term.VCon (id, [ index ]) when id = tags.var ->
      let index = Values.natural r (Values.operand r index) in
      Session.P_var (variable r reader index, r.token)
  | Term.VCon (id, [ index ]) when id = tags.absurd ->
      let index = Values.natural r (Values.operand r index) in
      ignore (variable r reader index);
      Session.P_absurd r.token
  | Term.VCon (id, [ content ]) when id = tags.lit ->
      literal r (Values.operand r content)
  | Term.VCon (id, [ _ ]) when id = tags.proj ->
      Session.unsupported r.e r.token "a generated projection pattern"
  | value -> Values.non_canonical r ~value "pattern"

and argument (r : Tc_run.t) reader value : Session.arg_pattern =
  match Values.view r value with
  | Term.VCon (id, [ info; item ]) when id = r.kit.arg ->
      let info = Values.operand r info in
      let item = Values.operand r item in
      let pattern = pattern r reader item in
      let visibility = Values.argument_info r info in
      { visibility; argument = None; pattern; origin = r.token }
  | value -> Values.non_canonical r ~value "argument"

(* Agda's [checkClauseTelescopeBindings]. *)
let check_bindings reader =
  let unbound position _ = not reader.bound.(position) in
  match List.filteri unbound (Array.to_list reader.names) with
  | [] -> ()
  | missing ->
      let variables =
        match missing with [ _ ] -> "variable " | _ -> "variables "
      in
      raise
        (Tc_run.Failed
           ("Missing bindings for telescope " ^ variables
          ^ String.concat ", " missing
          ^ ". All variables in the clause telescope must be bound in the \
             left-hand side."))
