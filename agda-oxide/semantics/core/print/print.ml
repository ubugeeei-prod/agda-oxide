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

(* How the arguments of an application are shown. [All] prints every
   argument as if it were explicit. [Visible] omits the hidden and instance
   arguments that the head's type declares, as Agda does by default, and
   [Braced] shows them in braces, as Agda's [--show-implicit] does. *)
module Arguments = struct
  type t = All | Visible | Braced
end

(* What a printed atom stands for: a global (definition, constructor or
   projection), a variable by its index into the printing names, a
   metavariable, a literal or a sort. Both are modules because [Core]
   includes this one beside [Term]'s constructors. *)
module Atom = struct
  type t =
    | Global of int
    | Variable of int
    | Metavariable of int
    | Literal
    | Sort
end

(* [meta_name] names a metavariable that stands for a named variable, such
   as a generalizable one, which is shown by its name alone. *)
(* [mark first last atom names] receives the byte range of each printed
   atom, in order, with the names in scope there. *)
let print ?(projections = Prefix) ?(meta_name = fun _ -> None)
    ?arguments:(arguments_mode = Arguments.All) ?mark st names term =
  let buffer = Buffer.create 64 in
  let add text = Buffer.add_string buffer text in
  let atom names atom text =
    match mark with
    | None -> add text
    | Some mark ->
        let first = Buffer.length buffer in
        add text;
        mark first (Buffer.length buffer) atom names
  in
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
  let rec go names precedence term =
    if Buffer.length buffer > 65536 then add "…"
    else
      match term with
      | Term.Var index -> (
          match List.nth_opt names index with
          | Some name -> atom names (Atom.Variable index) name
          | None -> add ("@" ^ string_of_int index))
      | Term.Def id | Term.Con id ->
          atom names (Atom.Global id)
            (Term.short_name (Term.global st id).Term.name)
      | Term.Meta id -> (
          match meta_name id with
          | Some name -> atom names (Atom.Metavariable id) name
          | None -> atom names (Atom.Metavariable id) ("_" ^ string_of_int id))
      | Term.Lit (Term.Nat number) ->
          atom names Atom.Literal (string_of_int number)
      | Term.Lit (Term.Wide_nat number) ->
          atom names Atom.Literal (Term.Wide.to_string number)
      | Term.Lit (Term.Float x) -> atom names Atom.Literal (Term.float_text x)
      | Term.Lit (Term.Text (bytes, start)) ->
          atom names Atom.Literal
            (Printf.sprintf "%S" (Term.text_contents bytes start))
      | Term.Lit (Term.Character code) ->
          atom names Atom.Literal (Printf.sprintf "'\\x%x'" code)
      | Term.Lit (Term.Word { high; low }) ->
          atom names Atom.Literal ("word64[" ^ Term.word_text ~high ~low ^ "]")
      | Term.Lit (Term.Name (Term.Defined_name id | Term.Refixed_name (id, _)))
        ->
          atom names Atom.Literal
            ("quote " ^ Term.short_name (Term.global st id).Term.name)
      | Term.Lit (Term.Name (Term.Copied_name { spelling; _ })) ->
          atom names Atom.Literal ("quote " ^ Term.short_name spelling)
      | Term.Lit (Term.Metavariable id) ->
          atom names Atom.Literal ("_" ^ string_of_int id)
      | Term.Sort (Term.Universe level) -> sort names precedence "Set" level
      | Term.Sort (Term.Proposition level) -> sort names precedence "Prop" level
      | Term.Sort (Term.Omega level) ->
          atom names Atom.Sort
            ("Setω" ^ if level > 0 then subscript level else "")
      | Term.Sort (Term.Strict level) -> sort names precedence "SSet" level
      | Term.Sort (Term.Strict_omega level) ->
          atom names Atom.Sort
            ("SSetω" ^ if level > 0 then subscript level else "")
      | Term.Sort (Term.Proposition_omega level) ->
          atom names Atom.Sort
            ("Propω" ^ if level > 0 then subscript level else "")
      | Term.Sort Term.Interval_universe -> atom names Atom.Sort "IUniv"
      | Term.Sort Term.Level_universe -> atom names Atom.Sort "LevelUniv"
      | Term.Sort Term.Size_universe -> atom names Atom.Sort "SizeUniv"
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
                  atom names (Atom.Global projection) field
              | Prefix | Postfix ->
                  atom names (Atom.Global projection) field;
                  add " ";
                  go names Atom record)
      | Term.App (Term.Def id, _) when id = Term.erased ->
          atom names (Atom.Global id)
            (Term.short_name (Term.global st id).Term.name)
      | Term.App _ -> (
          let head, arguments = Term.spine_view [] term in
          match (head, arguments) with
          | Term.Def id, [ _; Term.Lam (_, line); left; right ]
            when arguments_mode <> Arguments.All
                 && id = st.Term.faces.path
                 && not (Term.free_in 0 line) ->
              (* As Agda, a path type over a constant line is shown as
                 the equality [_≡_ {A = A}] that it unfolds from. *)
              parenthesize precedence Operator (fun () ->
                  go names Application left;
                  add " ";
                  atom names (Atom.Global id) "\xe2\x89\xa1";
                  add " ";
                  go names Application right)
          | Term.Def id, _ :: _ :: _ :: _ :: path :: (_ :: _ as rest)
            when (Term.global st id).Term.definition
                 = Term.Primitive Term.Path_apply ->
              (* Drop the four implicit arguments and print the path application. *)
              let application =
                List.fold_left (fun fn x -> Term.App (fn, x)) path rest
              in
              go names precedence application
          | Term.Meta id, _ when Option.is_some (meta_name id) ->
              atom names (Atom.Metavariable id) (Option.get (meta_name id))
          | _ -> (
              let name =
                match head with
                | Term.Def id | Term.Con id ->
                    Some (Term.short_name (Term.global st id).Term.name)
                | _ -> None
              in
              let prefix arguments =
                let shown = shown_arguments head arguments in
                match shown with
                | [] -> go names precedence head
                | shown ->
                    parenthesize precedence Application (fun () ->
                        go names Application head;
                        List.iter
                          (fun (visibility, argument) ->
                            add " ";
                            match visibility with
                            | Term.Explicit -> go names Atom argument
                            | Term.Implicit ->
                                add "{";
                                go names Binder argument;
                                add "}"
                            | Term.Instance ->
                                add "⦃ ";
                                go names Binder argument;
                                add " ⦄")
                          shown)
              in
              match name with
              | Some name when String.contains name '_' && name <> "_" -> (
                  let holes = List.length (String.split_on_char '_' name) - 1 in
                  match visible_arguments head arguments with
                  | `Visible _ when arguments_mode = Arguments.Braced ->
                      prefix arguments
                  | `Visible shown when List.length shown < holes ->
                      (* As Agda, a partial application shows its visible
                         arguments after the operator's name. *)
                      prefix shown
                  | `Visible shown when List.length shown = holes ->
                      if
                        not
                          (operator names precedence head name (`Visible shown))
                      then prefix arguments
                  | _ ->
                      (* Extra leading arguments, such as a record that a
                         field projects from, are taken to be parameters. *)
                      if
                        not
                          (operator names precedence head name
                             (`Unknown arguments))
                      then prefix arguments)
              | _ -> prefix arguments))
  and sort names precedence name level =
    match closed_level level with
    | Some 0 -> atom names Atom.Sort name
    | Some level -> atom names Atom.Sort (name ^ subscript level)
    | None ->
        parenthesize precedence Application (fun () ->
            atom names Atom.Sort name;
            add " ";
            go names Atom level)
  (* The arguments shown in an operator's holes. The head's type tells
     which arguments are hidden, so a partial application such as
     [_•_ {A} xs] is not shown as [A • xs]. A type that is not a written
     telescope cannot tell. Then the leading extra arguments are taken
     to be hidden. *)
  (* The arguments an application shows, with their visibility: all of
     them as explicit, or as the head's type declares them. *)
  and shown_arguments head arguments =
    match arguments_mode with
    | Arguments.All ->
        List.map (fun argument -> (Term.Explicit, argument)) arguments
    | Arguments.Visible | Arguments.Braced ->
        let rec walk type_ arguments =
          match (type_, arguments) with
          | _, [] -> []
          | Term.Pi (binder, _, codomain), argument :: rest ->
              (binder.Term.visibility, argument) :: walk codomain rest
          | _, argument :: rest -> (Term.Explicit, argument) :: walk type_ rest
        in
        let declared =
          match head with
          | Term.Def id | Term.Con id -> walk (telescope id arguments) arguments
          | _ -> List.map (fun argument -> (Term.Explicit, argument)) arguments
        in
        if arguments_mode = Arguments.Braced then declared
        else
          List.filter
            (fun (visibility, _) -> visibility = Term.Explicit)
            declared
  (* A constructor value omits its datatype's parameters, which its
     type still binds. An elaborated application can still have them. *)
  and telescope id arguments =
    let rec skip count type_ =
      match type_ with
      | Term.Pi (_, _, codomain) when count > 0 -> skip (count - 1) codomain
      | _ -> type_
    in
    let global = Term.global st id in
    match global.Term.definition with
    | Term.Constructor { parameters; fields; _ }
      when List.length arguments <= fields ->
        skip parameters global.type_
    | _ -> global.type_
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
    match head with
    | Term.Def id | Term.Con id -> (
        match visible (telescope id arguments) arguments with
        | Some shown -> `Visible shown
        | None -> `Unknown arguments)
    | _ -> `Unknown arguments
  and operator names precedence head name arguments =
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
                  (match head with
                  | Term.Def id | Term.Con id ->
                      atom names (Atom.Global id) part
                  | _ -> add part);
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
