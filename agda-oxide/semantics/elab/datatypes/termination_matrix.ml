module Compare = Termination_compare
module Group = Termination_group
module SizeChange = Size_change

(* The environment, its size, the types of the variables, and the variables
   usable for size decrease at the leaf whose calls are being compared. *)
type leaf = Term.operand list * int * (int * Term.value) list * int list Lazy.t

(* The call matrices of a group, as its clauses are walked. *)
type t = {
  graph : SizeChange.t ref;
  dot_heads : int list ref;
  current : leaf ref;
  no_leaf : leaf;
  sized : bool;
  sizes : Compare.sizes;
  opaque : Term.value;
  structural_column : int -> int -> bool;
  record :
    corner:SizeChange.order ->
    int ->
    Term.value list ->
    int ->
    int ->
    Term.value list ->
    unit;
}

(* The parameters of a function that recursion may descend on, when only some
   may. A dependent field type may mention a sibling whose termination is
   still being checked. Only unfold confirmed components when reading the
   parameters, and only for callers with calls. *)
let structural_parameters (e : Session.state) (group : Group.t) =
  let known = List.map (fun (id, _, _, _) -> (id, ref None)) group.functions in
  (* Every caller is a function of the group. Another would count every
     column. *)
  let outside = ref (Some None) in
  let read caller =
    if Options.without_k e.options then
      Some
        (Group.with_confirmed group (fun () ->
             Termination_terms.structural_parameters e
               (Term.global e.core caller).Term.type_value))
    else None
  in
  fun caller ->
    let cell = Option.value (List.assoc_opt caller known) ~default:outside in
    match !cell with
    | Some parameters -> parameters
    | None ->
        let parameters = read caller in
        cell := Some parameters;
        parameters

let is_captured capture slot =
  match capture with
  | Some capture when slot < Iarray.length capture ->
      Option.is_some (Iarray.get capture slot)
  | _ -> false

(* The bound of a variable whose type at the [current] leaf is [Size< u]. *)
let size_bound (e : Session.state) current level =
  let env, size, types, usable = !current in
  match List.assoc_opt level types with
  | Some type_ when level < size && List.mem level (Lazy.force usable) -> (
      (* Read the type at the leaf, where splits may have
         refined the variables it mentions. *)
      let type_ = Eval.eval e.core env (Eval.quote e.core size type_) in
      match Sizes.size_type e type_ with
      | Some (Some above) -> Some above
      | _ -> None)
  | _ -> None

(* Agda's [offsetFromConstructor]: a constructor of a record with
   eta, or of one not declared inductive, is not above its
   fields. *)
let constructor_offset (e : Session.state) constructor =
  let data = (Term.constructor_info e.core constructor).Term.datatype in
  match Session.datatype_of e data with
  | Some { Term.record = true; _ }
    when Term.eta_record e.core data
         || not (Session.Ids.mem e.session.inductive_records data) ->
      0
  | _ -> 1

let comparison (e : Session.state) sizes cutoff =
  {
    Compare.store = e.core;
    dot_heads = ref [];
    zero = Option.value ~default:(-1) (Session.builtin e "ZERO");
    suc = Option.value ~default:(-1) (Session.builtin e "SUC");
    offset = constructor_offset e;
    sizes;
    cutoff;
  }

(* The columns that an argument has to be compared with. Only a variable with
   the same rigid head relates to a bare parameter, so an argument with a
   rigid head skips the parameters that are other variables. *)
type columns = {
  (* The columns of the parameters that are this variable. *)
  variables : (int, int list) Hashtbl.t;
  (* Those of the other parameters. *)
  other : int list;
  every : int list;
}

let sort_columns core counts parameters =
  let variables = Hashtbl.create (Array.length parameters + 1) in
  let other = ref [] and every = ref [] in
  for column = Array.length parameters - 1 downto 0 do
    if counts column then every := column :: !every;
    match Eval.force core parameters.(column) with
    | _ when not (counts column) -> ()
    | Term.VRigid (level, []) ->
        let later =
          Option.value ~default:[] (Hashtbl.find_opt variables level)
        in
        Hashtbl.replace variables level (column :: later)
    | _ -> other := column :: !other
  done;
  { variables; other = !other; every = !every }

(* A matrix with few known entries, in which [compare row column] relates an
   argument to a parameter. The first row and column stand for the corner. *)
let sparse_matrix core ~corner ~rows columns arguments parameters compare =
  SizeChange.matrix_rows ~rows
    ~columns:(Array.length parameters + 1)
    (fun row emit ->
      if row = 0 then (if corner <> SizeChange.unknown then emit 0 corner)
      else
        let row = row - 1 in
        let emit_known column order =
          if order <> SizeChange.unknown then emit (column + 1) order
        in
        match Eval.force core arguments.(row) with
        | Term.VRigid (level, _) ->
            (* Both lists are in order, and so are the entries. *)
            let rec merge equal other =
              match (equal, other) with
              | column :: equal, [] ->
                  emit (column + 1) SizeChange.le;
                  merge equal []
              | column :: equal, next :: _ when column < next ->
                  emit (column + 1) SizeChange.le;
                  merge equal other
              | _, column :: other ->
                  emit_known column (compare row column);
                  merge equal other
              | [], [] -> ()
            in
            let equal =
              Option.value ~default:[]
                (Hashtbl.find_opt columns.variables level)
            in
            merge equal columns.other [@nontail]
        | _ ->
            let rec each = function
              | [] -> ()
              | column :: rest ->
                  emit_known column (compare row column);
                  each rest
            in
            each columns.every [@nontail])

(* Agda's call matrix: a row for each argument of the call and a column for
   each parameter of the caller, after the corner. A column that does not
   satisfy [counts] is unknown. *)
let call_matrix (context : Compare.context) ~corner ~counts size arguments
    parameters =
  let rows = Array.length arguments + 1
  and columns = Array.length parameters + 1 in
  let compare row column =
    Compare.compare_term context size arguments.(row) parameters.(column)
  in
  if SizeChange.uses_dense_rows ~rows ~columns then
    SizeChange.matrix ~rows ~columns (fun row column ->
        if row = 0 && column = 0 then corner
        else if row = 0 || column = 0 || not (counts (column - 1)) then
          SizeChange.unknown
        else compare (row - 1) (column - 1))
  else
    let sorted = sort_columns context.store counts parameters in
    sparse_matrix context.store ~corner ~rows sorted arguments parameters
      compare

let create (e : Session.state) captures (group : Group.t) =
  let parameters_of = structural_parameters e group in
  let structural_column caller =
    let capture = List.assoc_opt caller captures in
    let structural = parameters_of caller in
    fun column ->
      (not (is_captured capture column))
      &&
      match structural with
      | Some structural ->
          column < Array.length structural && structural.(column)
      | None -> true
  in
  let opaque = Eval.eval e.core [] (Term.Def Term.erased) in
  let graph = ref (SizeChange.create ~cutoff:group.cutoff ()) in
  let no_leaf = ([], 0, [], lazy []) in
  let current = ref no_leaf in
  let sized = Sizes.active e in
  let sizes =
    match Session.builtin e "SIZESUC" with
    | Some successor when sized ->
        { Compare.successor; bound = size_bound e current }
    | _ -> Compare.no_sizes
  in
  let context = comparison e sizes group.cutoff in
  let record ~corner caller parameters size callee arguments =
    (* Agda's graph has only the calls inside the component. *)
    if Group.same_component group callee caller then
      let capture = List.assoc_opt callee captures in
      let arguments =
        List.mapi
          (fun row argument ->
            if is_captured capture row then opaque else argument)
          arguments
        |> Array.of_list
      in
      let matrix =
        call_matrix context ~corner ~counts:(structural_column caller) size
          arguments (Array.of_list parameters)
      in
      SizeChange.add !graph ~caller ~callee matrix
  in
  let dot_heads = context.dot_heads in
  {
    graph;
    dot_heads;
    current;
    no_leaf;
    sized;
    sizes;
    opaque;
    structural_column;
    record;
  }
