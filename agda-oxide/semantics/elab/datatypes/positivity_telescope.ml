let variable level = { Term.operand_raw = Term.VRigid (level, []) }

(* A constant that predates the block mentions nothing of it, so the scan
   finds the same occurrences in its name as in its value. The value of a
   chain of definitions can be exponentially large. *)
let read (e : Session.state) ~first_open level value =
  Eval.quote_before e.core ~before:first_open level value

(* Whether a definition predates the open block. *)
let is_earlier ~first_open id = id >= 0 && id < first_open

(* Whether the term is a level variable, or the join of two. *)
let is_parameter = function
  | Term.App (Term.App (Term.Def join, Term.Var _), Term.Var _) ->
      join = Term.level_max
  | Term.Var _ -> true
  | _ -> false

(* Whether the term is an eta expansion of a variable. *)
let rec is_forwarded core depth = function
  | Term.Lam (_, body) ->
      Term.tick core;
      is_forwarded core (depth + 1) body
  | term ->
      let rec is_applied slot = function
        | Term.Var index -> slot = depth && index >= depth
        | Term.App (fn, Term.Var index) when index = slot ->
            is_applied (slot + 1) fn
        | _ -> false
      in
      is_applied 0 term

(* Whether the term applies a function that predates the open block. *)
let is_earlier_call core ~first_open term =
  match Term.spine_view [] term with
  | Term.Def id, _ :: _ when is_earlier ~first_open id -> (
      match (Term.global core id).Term.definition with
      | Term.Function _ -> true
      | _ -> false)
  | _ -> false

(* In a record field such as [Equiv R (build p ...)], normalizing the
   builder can expand its entire proof tree. Keep both calls for the
   occurrence graph only when they predate the block and every input is
   a variable, a level join, or an eta expansion of a variable. *)
let built_field core ~first_open level domain =
  match domain with
  | Term.App (_, builder)
    when is_earlier_call core ~first_open builder
         && is_earlier_call core ~first_open domain -> (
      let field = Unify.instantiate_solved core level domain in
      match field with
      | Term.App (fn, builder)
        when List.for_all is_parameter (snd (Term.spine_view [] fn))
             && List.for_all (is_forwarded core 0)
                  (snd (Term.spine_view [] builder)) -> (
          let env = List.init level (fun i -> variable (level - i - 1)) in
          match Eval.force core (Eval.eval core env builder) with
          | Term.VCon (_, _ :: _) -> Some field
          | _ -> None)
      | _ -> None)
  | _ -> None

(* A field indexed by a closed record builder over levels cannot hide
   a recursive occurrence in that builder: the definition predates the
   open block and the only arguments are variables. Keep this application
   compact while normalising every other index. *)
let compact_field (e : Session.state) ~first_open level env domain =
  let is_built = function
    | Term.EApp { Term.operand_raw } -> (
        match Eval.observed e.core operand_raw with
        | Term.VCon (_, _ :: _) -> true
        | _ -> false)
    | _ -> false
  in
  let is_compact argument =
    match Term.spine_view [] argument with
    | Term.Def fn, inputs when is_earlier ~first_open fn ->
        List.for_all (function Term.Var _ -> true | _ -> false) inputs
    | _ -> false
  in
  let normalize argument =
    if is_compact argument then argument
    else read e ~first_open level (Eval.eval e.core env argument)
  in
  match Term.spine_view [] domain with
  | Term.Def head, arguments when is_earlier ~first_open head -> (
      match Eval.observed e.core (Eval.eval e.core env domain) with
      | Term.VDef (id, spine)
        when head = id
             && List.length arguments = List.length spine
             && List.exists is_built spine ->
          let apply fn argument =
            Term.tick e.core;
            Term.App (fn, normalize argument)
          in
          Some (List.fold_left apply (Term.Def head) arguments)
      | _ -> None)
  | _ -> None

let rec drop_parameters count term =
  match term with
  | _ when count = 0 -> term
  | Term.Pi (_, _, body) -> drop_parameters (count - 1) body
  | _ -> raise (Term.Internal "constructor parameter telescope")

(* The next [count] domains, after those in [fields], and the target. *)
let rec split_fields count fields term =
  match term with
  | _ when count = 0 -> (List.rev fields, term)
  | Term.Pi (_, domain, rest) ->
      split_fields (count - 1) (domain :: fields) rest
  | _ -> raise (Term.Internal "constructor field telescope")

(* The telescope with its first field compact, when all the parameters are
   levels. *)
let with_compact_first (e : Session.state) ~first_open (info : Term.constructor)
    type_ =
  let rec visit level env = function
    | Term.Pi (_, domain, body) -> (
        Term.tick e.core;
        let body_env = variable level :: env in
        if level = info.parameters then
          let split field =
            let body = Eval.eval e.core body_env body in
            split_fields (info.fields - 1) [ field ]
              (read e ~first_open (level + 1) body)
          in
          Option.map split (compact_field e ~first_open level env domain)
        else
          match Eval.eval e.core env domain with
          | Term.VDef (id, []) when id = Term.level_type ->
              visit (level + 1) body_env body
          | _ -> None)
    | _ -> None
  in
  visit 0 [] type_

(* The telescope with [field] as its last domain. A final field cannot occur
   in any later domain. Read every earlier field and the target normally with
   the original variable levels. *)
let with_last_field (e : Session.state) ~first_open (info : Term.constructor)
    type_ field =
  let last = info.parameters + info.fields - 1 in
  let rec visit level env fields = function
    | Term.Pi (_, _, target) when level = last ->
        let target = Eval.eval e.core (variable level :: env) target in
        Some (List.rev (field :: fields), read e ~first_open (level + 1) target)
    | Term.Pi (_, domain, body) ->
        Term.tick e.core;
        let fields =
          if level < info.parameters then fields
          else read e ~first_open level (Eval.eval e.core env domain) :: fields
        in
        visit (level + 1) (variable level :: env) fields body
    | _ -> None
  in
  visit 0 [] [] type_

(* The telescope with its last field compact. *)
let with_compact_last (e : Session.state) ~first_open (info : Term.constructor)
    type_ =
  let last = info.parameters + info.fields - 1 in
  let rec find level = function
    | Term.Pi (_, _, body) when level < last -> find (level + 1) body
    | Term.Pi (_, domain, _) ->
        Option.bind
          (built_field e.core ~first_open last domain)
          (with_last_field e ~first_open info type_)
    | _ -> None
  in
  find 0 type_

(* The fields of a constructor after its datatype parameters, as de Bruijn
   domains in order, and its target, in normal form: upstream normalises
   the constructor telescope before it computes occurrences, so a field
   [Sel true D] is [D], and solved metavariables are replaced by their
   solutions. [type_] is the closed type to read. *)
let telescope (e : Session.state) ~first_open constructor type_ =
  let info = Session.constructor_of e constructor in
  let compact =
    match Session.datatype_of e info.datatype with
    | Some { Term.record = true; _ }
      when info.fields > 0
           && e.core.operand_capture = None
           && not (Eval.rewriting_active e.core) -> (
        match with_compact_first e ~first_open info type_ with
        | None when info.fields > 1 && e.core.call_inference = Term.Lossy ->
            with_compact_last e ~first_open info type_
        | telescope -> telescope)
    | _ -> None
  in
  match compact with
  | Some telescope -> telescope
  | None ->
      read e ~first_open 0 (Eval.eval e.core [] type_)
      |> drop_parameters info.parameters
      |> split_fields info.fields []
