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

(* [Core] includes this module, so keep the names of the steps apart. *)
module Printer = struct
  (* The options of one display and the text written so far. *)
  type t = {
    st : Term.t;
    buffer : Buffer.t;
    projections : projection_style;
    arguments : Arguments.t;
    meta_name : int -> string option;
    mark : (int -> int -> Atom.t -> string list -> unit) option;
  }

  let maximum_bytes = 65536
  let add printer text = Buffer.add_string printer.buffer text

  let atom printer names atom text =
    match printer.mark with
    | None -> add printer text
    | Some mark ->
        let first = Buffer.length printer.buffer in
        add printer text;
        mark first (Buffer.length printer.buffer) atom names

  let global_name printer id =
    Term.short_name (Term.global printer.st id).Term.name

  let global printer names id =
    atom printer names (Atom.Global id) (global_name printer id)

  let parenthesize printer precedence level body =
    if precedence > level then (
      add printer "(";
      body ();
      add printer ")")
    else body ()

  let fresh names name =
    let name = if name = "" then "_" else name in
    if name = "_" || not (List.mem name names) then name
    else
      let rec choose suffix =
        let candidate = name ^ subscript suffix in
        if List.mem candidate names then choose (suffix + 1) else candidate
      in
      choose 1

  let literal_text printer = function
    | Term.Nat number -> string_of_int number
    | Term.Wide_nat number -> Term.Wide.to_string number
    | Term.Float number -> Term.float_text number
    | Term.Text (bytes, start) ->
        Printf.sprintf "%S" (Term.text_contents bytes start)
    | Term.Character code -> Printf.sprintf "'\\x%x'" code
    | Term.Word { high; low } -> "word64[" ^ Term.word_text ~high ~low ^ "]"
    | Term.Name (Term.Defined_name id | Term.Refixed_name (id, _)) ->
        "quote " ^ global_name printer id
    | Term.Name (Term.Copied_name { spelling; _ }) ->
        "quote " ^ Term.short_name spelling
    | Term.Metavariable id -> "_" ^ string_of_int id

  let delimiters = function
    | Term.Explicit -> ("(", ")")
    | Term.Implicit -> ("{", "}")
    | Term.Instance -> ("⦃ ", " ⦄")

  (* The type that binds [arguments]. A constructor value omits its
     datatype's parameters, which its type still binds. An elaborated
     application can still have them. *)
  let telescope printer id arguments =
    let rec skip count type_ =
      match type_ with
      | Term.Pi (_, _, codomain) when count > 0 -> skip (count - 1) codomain
      | _ -> type_
    in
    let global = Term.global printer.st id in
    match global.Term.definition with
    | Term.Constructor { parameters; fields; _ }
      when List.length arguments <= fields ->
        skip parameters global.type_
    | _ -> global.type_

  (* The arguments an application shows, with their visibility: all of
     them as explicit, or as the head's type declares them. *)
  let shown_arguments printer head arguments =
    let explicit = List.map (fun argument -> (Term.Explicit, argument)) in
    let rec declared type_ arguments =
      match (type_, arguments) with
      | _, [] -> []
      | Term.Pi (binder, _, codomain), argument :: rest ->
          (binder.Term.visibility, argument) :: declared codomain rest
      | _, arguments -> explicit arguments
    in
    let declared () =
      match head with
      | Term.Def id | Term.Con id ->
          declared (telescope printer id arguments) arguments
      | _ -> explicit arguments
    in
    match printer.arguments with
    | Arguments.All -> explicit arguments
    | Arguments.Braced -> declared ()
    | Arguments.Visible ->
        List.filter
          (fun (visibility, _) -> visibility = Term.Explicit)
          (declared ())

  (* The explicit arguments, when the head's type is a written telescope
     that binds every argument. *)
  let visible_arguments printer head arguments =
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
    | Term.Def id | Term.Con id ->
        visible (telescope printer id arguments) arguments
    | _ -> None

  let rec drop count = function
    | _ :: rest when count > 0 -> drop (count - 1) rest
    | list -> list

  let rec term printer names precedence value =
    if Buffer.length printer.buffer > maximum_bytes then add printer "…"
    else
      match value with
      | Term.Var index -> (
          match List.nth_opt names index with
          | Some name -> atom printer names (Atom.Variable index) name
          | None -> add printer ("@" ^ string_of_int index))
      | Term.Def id | Term.Con id -> global printer names id
      | Term.Meta id ->
          let name =
            match printer.meta_name id with
            | Some name -> name
            | None -> "_" ^ string_of_int id
          in
          atom printer names (Atom.Metavariable id) name
      | Term.Lit literal ->
          atom printer names Atom.Literal (literal_text printer literal)
      | Term.Sort value -> sort printer names precedence value
      | Term.Lam (binder, body) ->
          parenthesize printer precedence Binder (fun () ->
              lambda printer names binder body)
      | Term.Pi (binder, domain, codomain) ->
          parenthesize printer precedence Binder (fun () ->
              function_type printer names binder domain codomain)
      | Term.Proj (record, _, projection) ->
          parenthesize printer precedence Application (fun () ->
              project printer names record projection)
      | Term.App (Term.Def id, _) when id = Term.erased ->
          global printer names id
      | Term.App _ -> application printer names precedence value

  and sort printer names precedence value =
    let named name = atom printer names Atom.Sort name in
    let numbered name level =
      named (name ^ if level > 0 then subscript level else "")
    in
    let at name level =
      match closed_level level with
      | Some level -> numbered name level
      | None ->
          parenthesize printer precedence Application (fun () ->
              named name;
              add printer " ";
              term printer names Atom level)
    in
    match value with
    | Term.Universe level -> at "Set" level
    | Term.Proposition level -> at "Prop" level
    | Term.Strict level -> at "SSet" level
    | Term.Omega level -> numbered "Setω" level
    | Term.Strict_omega level -> numbered "SSetω" level
    | Term.Proposition_omega level -> numbered "Propω" level
    | Term.Interval_universe -> named "IUniv"
    | Term.Level_universe -> named "LevelUniv"
    | Term.Size_universe -> named "SizeUniv"

  and lambda printer names binder body =
    let name = fresh names binder.Term.name in
    add printer "λ ";
    add printer
      (if binder.visibility = Term.Implicit then "{" ^ name ^ "}" else name);
    add printer " → ";
    term printer (name :: names) Binder body

  and function_type printer names binder domain codomain =
    if binder.Term.irrelevant then add printer ".";
    if binder.erased then add printer "@0 ";
    if binder.visibility = Term.Explicit && not (Term.free_in 0 codomain) then (
      term printer names Operator domain;
      add printer " → ";
      term printer ("_" :: names) Binder codomain)
    else
      let name = fresh names binder.name in
      let opening, closing = delimiters binder.visibility in
      add printer (opening ^ name ^ " : ");
      term printer names Binder domain;
      add printer (closing ^ " → ");
      term printer (name :: names) Binder codomain

  and project printer names record projection =
    let field = global_name printer projection in
    match printer.projections with
    | Postfix when not (String.contains field '_') ->
        term printer names Application record;
        add printer " .";
        atom printer names (Atom.Global projection) field
    | Prefix | Postfix ->
        atom printer names (Atom.Global projection) field;
        add printer " ";
        term printer names Atom record

  and application printer names precedence value =
    match Term.spine_view [] value with
    | Term.Def id, [ _; Term.Lam (_, line); left; right ]
      when printer.arguments <> Arguments.All
           && id = printer.st.Term.faces.path
           && not (Term.free_in 0 line) ->
        (* As Agda, a path type over a constant line is shown as
           the equality [_≡_ {A = A}] that it unfolds from. *)
        parenthesize printer precedence Operator (fun () ->
            term printer names Application left;
            add printer " ";
            atom printer names (Atom.Global id) "≡";
            add printer " ";
            term printer names Application right)
    | Term.Def id, _ :: _ :: _ :: _ :: path :: (_ :: _ as rest)
      when (Term.global printer.st id).Term.definition
           = Term.Primitive Term.Path_apply ->
        (* Drop the four implicit arguments and print the path application. *)
        term printer names precedence
          (List.fold_left (fun fn x -> Term.App (fn, x)) path rest)
    | Term.Meta id, _ when Option.is_some (printer.meta_name id) ->
        term printer names precedence (Term.Meta id)
    | ((Term.Def id | Term.Con id) as head), arguments ->
        let name = global_name printer id in
        if String.contains name '_' && name <> "_" then
          mixfix printer names precedence id head name arguments
        else prefix printer names precedence head arguments
    | head, arguments -> prefix printer names precedence head arguments

  and prefix printer names precedence head arguments =
    match shown_arguments printer head arguments with
    | [] -> term printer names precedence head
    | shown ->
        parenthesize printer precedence Application (fun () ->
            term printer names Application head;
            List.iter
              (fun (visibility, argument) ->
                add printer " ";
                if visibility = Term.Explicit then
                  term printer names Atom argument
                else
                  let opening, closing = delimiters visibility in
                  add printer opening;
                  term printer names Binder argument;
                  add printer closing)
              shown)

  (* The head's type tells which arguments are hidden, so a partial
     application such as [_•_ {A} xs] is not shown as [A • xs]. *)
  and mixfix printer names precedence id head name arguments =
    let parts = String.split_on_char '_' name in
    let holes = List.length parts - 1 in
    let fill = operator printer names precedence id parts in
    match visible_arguments printer head arguments with
    | Some _ when printer.arguments = Arguments.Braced ->
        prefix printer names precedence head arguments
    | Some shown when List.length shown < holes ->
        (* As Agda, a partial application shows its visible
           arguments after the operator's name. *)
        prefix printer names precedence head shown
    | Some shown when List.length shown = holes -> fill shown
    | Some _ -> prefix printer names precedence head arguments
    | None ->
        (* A type that is not a written telescope cannot tell. Extra
           leading arguments, such as a record that a field projects
           from, are taken to be parameters. *)
        let extra = List.length arguments - holes in
        if extra < 0 then prefix printer names precedence head arguments
        else fill (drop extra arguments)

  (* Fill the holes between the [parts] of an operator. *)
  and operator printer names precedence id parts arguments =
    let rec fill ~first parts arguments =
      let separate () = if not first then add printer " " in
      match (parts, arguments) with
      | "" :: parts, argument :: arguments ->
          separate ();
          term printer names Application argument;
          fill ~first:false parts arguments
      | "" :: _, [] | [], _ -> ()
      | part :: parts, arguments -> (
          separate ();
          atom printer names (Atom.Global id) part;
          match arguments with
          | [] -> ()
          | argument :: arguments ->
              add printer " ";
              term printer names Application argument;
              fill ~first:false parts arguments)
    in
    parenthesize printer precedence Operator (fun () ->
        fill ~first:true parts arguments)
end

(* [meta_name] names a metavariable that stands for a named variable, such
   as a generalizable one, which is shown by its name alone.
   [mark first last atom names] receives the byte range of each printed
   atom, in order, with the names in scope there. *)
let print ?(projections = Prefix) ?(meta_name = fun _ -> None)
    ?(arguments = Arguments.All) ?mark st names term =
  let buffer = Buffer.create 64 in
  Printer.term
    { Printer.st; buffer; projections; arguments; meta_name; mark }
    names Binder term;
  Buffer.contents buffer
