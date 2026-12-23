(* Operators. *)

include Operator_notations
include Operator_readings

(* Insert references to the binders for the open holes. Their origin is only
   for diagnostics. The spelling remains available to the written operands. *)
let section_ends_operands level left right arguments =
  Mixfix.Section_operand (left, level)
  :: (arguments @ [ Mixfix.Section_operand (right, level + 1) ])

let section_operands level side origin arguments =
  let local = Mixfix.Section_operand (origin, level) in
  let hole =
    match side with
    | Mixfix.Before -> 0
    | Mixfix.After -> List.length arguments
    | Mixfix.Within hole -> hole
  in
  let rec insert index = function
    | rest when index = hole -> local :: rest
    | argument :: rest -> argument :: insert (index + 1) rest
    | [] -> [ local ]
  in
  insert 0 arguments

(* Bind the first of several open holes: the section that remains has the
   inserted operand in place of that hole. *)
let section_first_hole level name origin holes arguments =
  match holes with
  | first :: rest ->
      let arguments =
        section_operands level (Mixfix.Within first) origin arguments
      in
      let rest =
        match rest with
        | [ last ] ->
            Mixfix.Section (Mixfix.Within last, name, origin, arguments)
        | rest -> Mixfix.Section_holes (name, origin, rest, arguments)
      in
      rest
  | [] -> raise (Term.Internal "a section without open holes")

let tree_of ?sections ?constructors e ctx (expr : Parse.expr) =
  match expr.form with
  | Parse.Raw_app atoms ->
      Operator_readings.resolve_operators ?sections ?constructors e ctx atoms
  | _ -> Mixfix.Leaf expr

(* An extended lambda defines a fresh function. Its left-hand side must
   resolve as an application of that head, left available here as an atom
   which never participates in names or fixities. *)
let (resolve_pattern_arguments @ portable) e ctx (atoms : Parse.expr list) =
  let module Notation = Operator_notations in
  let module Readings = Operator_readings in
  try
    match atoms with
    | [] -> []
    | first :: _ ->
        List.iter (fun _ -> Term.tick e.Session.core) atoms;
        let head =
          { Parse.first = first.first; last = first.first; form = Underscore }
        in
        let atoms = head :: atoms in
        let tails = Notation.qualified_tails ~constructors:true e atoms in
        let constructor_like atom =
          let constructor entity =
            match Session.alias_target entity with
            | Session.Constructors _ | Session.Synonym _ -> true
            | _ -> false
          in
          match Session.find_entity e atom with
          | Some (Session.Ambiguous entries) -> List.exists constructor entries
          | Some entity -> constructor entity
          | None -> false
        in
        (* A constructor or synonym can take patterns as arguments. A
           qualified name can stand for one on its own, or serve as an
           operator part, but cannot introduce a variable. *)
        let rec admissible (tree : Parse.expr Mixfix.tree) =
          match tree with
          | Mixfix.Leaf ({ form = Parse.Ident; _ } as atom)
            when atom.first <> atom.last ->
              constructor_like atom
          | Mixfix.Leaf _ -> true
          | Mixfix.Apply
              (Mixfix.Leaf ({ form = Parse.Ident; _ } as atom), arguments) ->
              constructor_like atom && List.for_all admissible arguments
          | Mixfix.Operator (_, _, arguments) ->
              List.for_all admissible arguments
          | Mixfix.Apply _ | Mixfix.Section _ | Mixfix.Section_ends _
          | Mixfix.Section_holes _ | Mixfix.Section_operand _ ->
              false
        in
        let choice = function
          | Mixfix.Apply (Mixfix.Leaf found, arguments) when found == head ->
              if List.for_all admissible arguments then Some arguments else None
          | _ -> None
        in
        let primary =
          Mixfix.resolve
            (Array.of_list
               (List.map
                  (Readings.classify ~constructors:true ~tails ~sections:false e
                     ctx)
                  atoms))
        in
        let rec choose selected = function
          | [] -> (
              match selected with
              | Some arguments -> arguments
              | None ->
                  Session.fail e first.first
                    "could not parse these lambda patterns")
          | tree :: rest -> (
              match (selected, choice tree) with
              | _, None -> choose selected rest
              | None, (Some _ as found) -> choose found rest
              | Some _, Some _ ->
                  Session.fail e first.first
                    "ambiguous mixfix patterns in this lambda")
        in
        let selected =
          match primary with Ok tree -> choice tree | Error _ -> None
        in
        choose selected
          (Readings.readings ~constructors:true ~tails ~sections:false e ctx
             atoms)
  with Mixfix.Resource_exhausted -> raise (Term.Resource_exhausted Term.Steps)

let rec first_token e = function
  | Mixfix.Leaf (atom : Parse.expr) | Mixfix.Section_operand (atom, _) ->
      atom.first
  | Mixfix.Apply (head, _) -> first_token e head
  | ( Mixfix.Operator (_, (origin : Parse.expr), arguments)
    | Mixfix.Section (_, _, (origin : Parse.expr), arguments)
    | Mixfix.Section_ends (_, (origin : Parse.expr), _, arguments)
    | Mixfix.Section_holes (_, (origin : Parse.expr), _, arguments) ) as node
    -> (
      (* Allocated at the first operator, so sources without any pay nothing. *)
      if Array.length e.Session.first_tokens = 0 then
        e.first_tokens <- Array.make 1024 None;
      let cache = e.first_tokens in
      let slot = origin.first land (Array.length cache - 1) in
      match cache.(slot) with
      | Some (cached, token) when cached == node -> token
      | _ ->
          let token =
            match arguments with
            | argument :: _ -> min origin.first (first_token e argument)
            | [] -> origin.first
          in
          cache.(slot) <- Some (node, token);
          token)

let tree_token e (tree : Parse.expr Mixfix.tree) = first_token e tree

let nat_literal e token =
  let number = Lex.natural e.Session.tokens token in
  if number >= 0 then Term.Nat number
  else
    let s = Session.text e token in
    let start = if Lex.kind e.tokens token = Lex.Negative then 1 else 0 in
    let radix, first =
      if String.length s > start + 2 && s.[start] = '0' then
        match s.[start + 1] with
        | 'x' -> (16, start + 2)
        | 'b' -> (2, start + 2)
        | _ -> (10, start)
      else (10, start)
    in
    let digits =
      if first = 0 then s else String.sub s first (String.length s - first)
    in
    Term.natural_result (Term.Wide.of_digits ~radix digits)

type argument = {
  arg_visibility : Term.visibility;
  arg_name : string option;
  arg_tree : Parse.expr Mixfix.tree;
  (* Names that a notation binds in this argument, outermost first. *)
  arg_binders : Parse.expr list;
  (* An argument that is no syntax of this source, such as a part of a
     pattern synonym: how to check it against a type. [arg_tree] then only
     says where it stands. *)
  arg_checker : (Session.ctx -> Term.value -> Term.term) option;
}

(* Whether [argument] can be written for [binder]. *)
let accepts (binder : Term.binder) argument =
  binder.visibility = argument.arg_visibility
  &&
  match argument.arg_name with
  | None -> true
  | Some name -> String.equal name binder.name

let argument_of e (tree : Parse.expr Mixfix.tree) =
  match tree with
  | Mixfix.Leaf { form = Parse.Braces inner; _ } -> (
      match inner.form with
      | Parse.Named (name, value) ->
          {
            arg_visibility = Term.Implicit;
            arg_name = Some (Session.text e name);
            arg_tree = Mixfix.Leaf value;
            arg_binders = [];
            arg_checker = None;
          }
      | _ ->
          {
            arg_visibility = Term.Implicit;
            arg_name = None;
            arg_tree = Mixfix.Leaf inner;
            arg_binders = [];
            arg_checker = None;
          })
  | Mixfix.Leaf { form = Parse.Double_braces inner; _ } -> (
      match inner.form with
      | Parse.Named (name, value) ->
          {
            arg_visibility = Term.Instance;
            arg_name = Some (Session.text e name);
            arg_tree = Mixfix.Leaf value;
            arg_binders = [];
            arg_checker = None;
          }
      | _ ->
          {
            arg_visibility = Term.Instance;
            arg_name = None;
            arg_tree = Mixfix.Leaf inner;
            arg_binders = [];
            arg_checker = None;
          })
  | _ ->
      {
        arg_visibility = Term.Explicit;
        arg_name = None;
        arg_tree = tree;
        arg_binders = [];
        arg_checker = None;
      }

let closed_level_term level =
  let rec go term count =
    if count = 0 then term
    else go (Term.App (Term.Def Term.level_suc, term)) (count - 1)
  in
  go (Term.Def Term.level_zero) level

let closed_level level = Term.VLevel (level, [])

let visibility_of = function
  | Parse.Explicit -> Term.Explicit
  | Parse.Implicit -> Term.Implicit
  | Parse.Instance -> Term.Instance

(* One name that a lambda or function type binds. *)
type bound_name = {
  token : int;
  spelling : string;
  visibility : Term.visibility;
  annotation : Parse.expr option;  (** Shared by the names of a group. *)
  irrelevant : bool;
  quantity : Parse.erasure option;
  pattern : Parse.expr option;
      (** What takes the unnamed variable of [((a , b) : T)] apart. *)
  tactic : Parse.expr option;
}

let plain_name token spelling =
  {
    token;
    spelling;
    visibility = Term.Explicit;
    annotation = None;
    irrelevant = false;
    quantity = None;
    pattern = None;
    tactic = None;
  }

(* An explicit name without an annotation or modality. *)
let is_plain_name = function
  | {
      visibility = Term.Explicit;
      annotation = None;
      irrelevant = false;
      quantity = None;
      pattern = None;
      tactic = None;
      _;
    } ->
      true
  | _ -> false

(* One name for every name of every binding. *)
let lambda_names e (bindings : Parse.binding list) =
  Session.note_binders e bindings;
  let bound_name (binding : Parse.binding) token ~named =
    let spelling =
      if
        (not named) || (Lex.token e.Session.tokens token).#kind = Lex.Underscore
      then "_"
      else Session.text e token
    in
    {
      token;
      spelling;
      visibility = visibility_of binding.visibility;
      annotation = binding.type_;
      irrelevant = binding.irrelevant;
      quantity = binding.erasure;
      pattern = binding.pattern;
      tactic = binding.tactic;
    }
  in
  List.concat_map
    (fun (binding : Parse.binding) ->
      (match binding.local with
      | Some (Local_open { token; _ } | Local_let (token, _)) ->
          Session.unsupported e token
            "a declaration in a telescope that is not a module's"
      | None -> ());
      match (binding.pattern, binding.names) with
      | Some _, name :: _ -> [ bound_name binding name ~named:true ]
      | Some pattern, [] -> [ bound_name binding pattern.first ~named:false ]
      | None, names -> List.map (bound_name binding ~named:true) names)
    bindings

let binder_spelling e name =
  if (Lex.token e.Session.tokens name).#kind = Lex.Underscore then "_"
  else Session.text e name

(* Lift each application with [pure] and [_<*>_], then combine alternatives
   with [_<|>_] from the right. The enclosing scope supplies these names. *)
let idiom e ctx (origin : Parse.expr) alternatives =
  let require name =
    if Context.lookup ctx name < 0 && Scope.find e.Session.scope name = None
    then
      Session.fail e origin.first
        (name ^ " needs to be in scope to use idiom brackets")
  in
  let call name arguments = Mixfix.Operator (name, origin, arguments) in
  let lift (branch : Parse.expr) =
    Term.tick e.core;
    let head, arguments =
      match tree_of e ctx branch with
      | Mixfix.Apply (head, arguments) -> (head, arguments)
      | Mixfix.Operator (name, operator, arguments) ->
          (Mixfix.Operator (name, operator, []), arguments)
      | Mixfix.Section _ | Mixfix.Section_ends _ | Mixfix.Section_holes _ ->
          Session.fail e branch.first
            "naked sections are not allowed in idiom brackets"
      | tree -> (tree, [])
    in
    List.fold_left
      (fun left argument ->
        (match argument with
        | Mixfix.Leaf
            { Parse.first; form = Parse.Braces _ | Parse.Double_braces _; _ } ->
            Session.fail e first
              "only regular arguments are allowed in idiom brackets"
        | _ -> ());
        call "_<*>_" [ left; argument ])
      (call "pure" [ head ]) arguments
  in
  match alternatives with
  | [] ->
      require "empty";
      call "empty" []
  | first :: rest -> (
      if rest <> [] then require "_<|>_";
      require "pure";
      require "_<*>_";
      let first = lift first in
      match List.rev_map lift rest with
      | [] -> first
      | last :: rest ->
          let suffix =
            List.fold_left
              (fun right left -> call "_<|>_" [ left; right ])
              last rest
          in
          call "_<|>_" [ first; suffix ])

let html = Html_terms.elaborate
