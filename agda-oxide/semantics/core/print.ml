(* Display. Operators print in mixfix form when fully applied. *)
let subscript number =
  let digits = string_of_int number in
  String.concat ""
    (List.init (String.length digits) (fun index ->
         let digit = Char.code digits.[index] - Char.code '0' in
         Printf.sprintf "\xe2\x82%c" (Char.chr (0x80 + digit))))

let rec closed_level = function
  | Term.Def id when id = Term.level_zero -> Some 0
  | Term.App (Term.Def id, level) when id = Term.level_suc ->
      Option.map (fun level -> level + 1) (closed_level level)
  | _ -> None

type precedence = Binder | Operator | Application | Atom
type projection_style = Prefix | Postfix

let path_application st term =
  match Term.spine_view [] term with
  | Term.Def id, _ :: _ :: _ :: _ :: _ :: _ :: _ -> (
      match (Term.global st id).Term.definition with
      | Term.Primitive Term.Path_apply -> true
      | _ -> false)
  | _ -> false

(* [meta_name] names a metavariable that stands for a named variable, such
   as a generalizable one, which is shown by its name alone. *)
let print ?(projections = Prefix) ?(meta_name = fun _ -> None) st names term =
  let buffer = Buffer.create 64 in
  let add text = Buffer.add_string buffer text in
  let fresh names name =
    let name = if name = "" then "_" else name in
    if name = "_" || not (List.mem name names) then name
    else
      let rec choose suffix =
        let candidate = name ^ subscript suffix in
        if List.mem candidate names then choose (suffix + 1) else candidate
      in
      choose 1
  in
  let named_meta term =
    match fst (Term.spine_view [] term) with
    | Term.Meta id -> meta_name id
    | _ -> None
  in
  let rec go names precedence term =
    if Buffer.length buffer > 65536 then add "…"
    else
      match term with
      | Term.Var index -> (
          match List.nth_opt names index with
          | Some name -> add name
          | None -> add ("@" ^ string_of_int index))
      | Term.Def id | Term.Con id ->
          add (Term.short_name (Term.global st id).Term.name)
      | Term.Meta id -> (
          match meta_name id with
          | Some name -> add name
          | None -> add ("_" ^ string_of_int id))
      | Term.Lit (Term.Nat number) -> add (string_of_int number)
      | Term.Lit (Term.Wide_nat number) -> add (Term.Wide.to_string number)
      | Term.Lit (Term.Float x) -> add (Term.float_text x)
      | Term.Lit (Term.Text (bytes, start)) ->
          add (Printf.sprintf "%S" (Term.text_contents bytes start))
      | Term.Lit (Term.Character code) -> add (Printf.sprintf "'\\x%x'" code)
      | Term.Lit (Term.Word { high; low }) ->
          add ("word64[" ^ Term.word_text ~high ~low ^ "]")
      | Term.Lit (Term.Name (Term.Defined_name id | Term.Refixed_name (id, _)))
        ->
          add ("quote " ^ Term.short_name (Term.global st id).Term.name)
      | Term.Lit (Term.Name (Term.Copied_name { spelling; _ })) ->
          add ("quote " ^ Term.short_name spelling)
      | Term.Lit (Term.Metavariable id) -> add ("_" ^ string_of_int id)
      | Term.Sort (Term.Universe level) -> sort names precedence "Set" level
      | Term.Sort (Term.Proposition level) -> sort names precedence "Prop" level
      | Term.Sort (Term.Omega level) ->
          add "Setω";
          if level > 0 then add (subscript level)
      | Term.Sort (Term.Strict level) -> sort names precedence "SSet" level
      | Term.Sort (Term.Strict_omega level) ->
          add "SSetω";
          if level > 0 then add (subscript level)
      | Term.Sort (Term.Proposition_omega level) ->
          add "Propω";
          if level > 0 then add (subscript level)
      | Term.Sort Term.Interval_universe -> add "IUniv"
      | Term.Sort Term.Level_universe -> add "LevelUniv"
      | Term.Sort Term.Size_universe -> add "SizeUniv"
      | Term.Lam (binder, body) ->
          let name = fresh names binder.Term.name in
          parenthesize precedence Binder (fun () ->
              add "λ ";
              if binder.visibility = Term.Implicit then add "{";
              add name;
              if binder.visibility = Term.Implicit then add "}";
              add " → ";
              go (name :: names) Binder body)
      | Term.Pi (binder, domain, codomain) ->
          parenthesize precedence Binder (fun () ->
              if binder.Term.irrelevant then add ".";
              if binder.erased then add "@0 ";
              if
                binder.visibility = Term.Explicit
                && not (Term.free_in 0 codomain)
              then (
                go names Operator domain;
                add " → ";
                go ("_" :: names) Binder codomain)
              else
                let name = fresh names binder.name in
                let opening, closing =
                  match binder.visibility with
                  | Term.Explicit -> ("(", ")")
                  | Term.Implicit -> ("{", "}")
                  | Term.Instance -> ("⦃ ", " ⦄")
                in
                add opening;
                add name;
                add " : ";
                go names Binder domain;
                add closing;
                add " → ";
                go (name :: names) Binder codomain)
      | Term.Proj (record, _, projection) ->
          let field = Term.short_name (Term.global st projection).Term.name in
          parenthesize precedence Application (fun () ->
              match projections with
              | Postfix when not (String.contains field '_') ->
                  go names Application record;
                  add " .";
                  add field
              | Prefix | Postfix ->
                  add field;
                  add " ";
                  go names Atom record)
      | Term.App (Term.Def id, _) when id = Term.erased ->
          add (Term.short_name (Term.global st id).Term.name)
      | Term.App _ when path_application st term ->
          (* A path application is written as an application. *)
          let _, arguments = Term.spine_view [] term in
          go names precedence
            (match List.filteri (fun index _ -> index >= 4) arguments with
            | path :: rest ->
                List.fold_left (fun fn x -> Term.App (fn, x)) path rest
            | [] -> term)
      | Term.App _ when Option.is_some (named_meta term) ->
          add (Option.get (named_meta term))
      | Term.App _ -> (
          let head, arguments = Term.spine_view [] term in
          let name =
            match head with
            | Term.Def id | Term.Con id ->
                Some (Term.short_name (Term.global st id).Term.name)
            | _ -> None
          in
          let prefix = function
            | [] -> go names precedence head
            | arguments ->
                parenthesize precedence Application (fun () ->
                    go names Application head;
                    List.iter
                      (fun argument ->
                        add " ";
                        go names Atom argument)
                      arguments)
          in
          match name with
          | Some name when String.contains name '_' && name <> "_" -> (
              let holes = List.length (String.split_on_char '_' name) - 1 in
              match visible_arguments head arguments with
              | `Visible shown when List.length shown < holes ->
                  (* As Agda, a partial application shows its visible
                     arguments after the operator's name. *)
                  prefix shown
              | `Visible shown when List.length shown = holes ->
                  if not (operator names precedence name (`Visible shown)) then
                    prefix arguments
              | _ ->
                  (* Extra leading arguments, such as a record that a
                     field projects from, are taken to be parameters. *)
                  if not (operator names precedence name (`Unknown arguments))
                  then prefix arguments)
          | _ -> prefix arguments)
  and sort names precedence name level =
    match closed_level level with
    | Some 0 -> add name
    | Some level -> add (name ^ subscript level)
    | None ->
        parenthesize precedence Application (fun () ->
            add name;
            add " ";
            go names Atom level)
  (* The arguments shown in an operator's holes. The head's type tells
     which arguments are hidden, so a partial application such as
     [_•_ {A} xs] is not shown as [A • xs]. A type that is not a written
     telescope cannot tell. Then the leading extra arguments are taken
     to be hidden. *)
  and visible_arguments head arguments =
    let rec visible type_ arguments =
      match (type_, arguments) with
      | _, [] -> Some []
      | Term.Pi (binder, _, codomain), argument :: rest ->
          Option.map
            (fun shown ->
              if binder.Term.visibility = Term.Explicit then argument :: shown
              else shown)
            (visible codomain rest)
      | _ -> None
    in
    (* A constructor value omits its datatype's parameters, which its
       type still binds. An elaborated application can still have them. *)
    let rec skip count type_ =
      match type_ with
      | Term.Pi (_, _, codomain) when count > 0 -> skip (count - 1) codomain
      | _ -> type_
    in
    let telescope id =
      let global = Term.global st id in
      match global.Term.definition with
      | Term.Constructor { parameters; fields; _ }
        when List.length arguments <= fields ->
          skip parameters global.type_
      | _ -> global.type_
    in
    match head with
    | Term.Def id | Term.Con id -> (
        match visible (telescope id) arguments with
        | Some shown -> `Visible shown
        | None -> `Unknown arguments)
    | _ -> `Unknown arguments
  and operator names precedence name arguments =
    (* Fill the holes with the visible arguments. *)
    let parts = String.split_on_char '_' name in
    let holes = List.length parts - 1 in
    let arguments =
      match arguments with
      | `Visible shown when List.length shown = holes -> Some shown
      | `Visible _ -> None
      | `Unknown arguments ->
          let count = List.length arguments in
          if count < holes then None
          else
            let rec drop count list =
              if count = 0 then list else drop (count - 1) (List.tl list)
            in
            Some (drop (count - holes) arguments)
    in
    match arguments with
    | None -> false
    | Some arguments ->
        let arguments = ref arguments in
        parenthesize precedence Operator (fun () ->
            let first = ref true in
            List.iteri
              (fun index part ->
                if part <> "" then (
                  if not !first then add " ";
                  add part;
                  first := false);
                if index < holes then (
                  if not !first then add " ";
                  go names Application (List.hd !arguments);
                  arguments := List.tl !arguments;
                  first := false))
              parts);
        true
  and parenthesize precedence level body =
    if precedence > level then (
      add "(";
      body ();
      add ")")
    else body ()
  in
  go names Binder term;
  Buffer.contents buffer
