(* Audits of one source file. [dune build @lint] runs them per directory
   through [verify io-audit] and [verify import-audit]; [verify
   io-boundaries] runs the I/O audit over every production source. *)

exception Rejected of string

let fail message = raise (Rejected message)
let read_file = Exec.read_file
let suffix extension path = Filename.check_suffix path extension

(* The production I/O boundary: only the executable root and its effect
   handler may refer to these. *)
let io_handler = "agda-oxide/bin/cli_io.ml"

let host_modules =
  [
    "Unix";
    "UnixLabels";
    "In_channel";
    "Out_channel";
    "Random";
    "Runtime_events";
    "Dynlink";
    "Scanf";
    "Gc";
  ]

let channel_values =
  [ "in_channel"; "out_channel"; "stdin"; "stdout"; "stderr" ]

let channel_operations =
  [
    "open_in";
    "open_in_bin";
    "open_in_gen";
    "open_out";
    "open_out_bin";
    "open_out_gen";
    "close_in";
    "close_in_noerr";
    "close_out";
    "close_out_noerr";
    "input_char";
    "input_byte";
    "input_line";
    "input_binary_int";
    "input_value";
    "really_input";
    "really_input_string";
    "output_char";
    "output_byte";
    "output_string";
    "output_bytes";
    "output_substring";
    "output_binary_int";
    "output_value";
    "seek_in";
    "seek_out";
    "pos_in";
    "pos_out";
    "in_channel_length";
    "out_channel_length";
    "set_binary_mode_in";
    "set_binary_mode_out";
    "print_char";
    "print_string";
    "print_bytes";
    "print_int";
    "print_float";
    "print_endline";
    "print_newline";
    "prerr_char";
    "prerr_string";
    "prerr_bytes";
    "prerr_int";
    "prerr_float";
    "prerr_endline";
    "prerr_newline";
    "read_line";
    "read_int";
    "read_int_opt";
    "read_float";
    "read_float_opt";
    "at_exit";
    "exit";
    "flush";
    "flush_all";
  ]

let call_names = [ "input"; "output" ]

let compiler_primitives =
  [
    "%array_length";
    "%array_safe_get";
    "%array_safe_set";
    "%array_to_iarray";
    "%array_unsafe_get";
    "%box_int32";
    "%box_int64";
    "%caml_bytes_get32u";
    "%caml_bytes_get64u";
    "%caml_bytes_set32u";
    "%caml_bytes_set64u";
    "%caml_string_get32u";
    "%caml_string_get64u";
    "%makearray_dynamic";
    "%unbox_int32";
    "%unbox_int64";
  ]

let fail_at path location message =
  let position = location.Location.loc_start in
  fail
    (Printf.sprintf "%s:%d:%d: %s" path position.pos_lnum
       (position.pos_cnum - position.pos_bol + 1)
       message)

let rec longident_parts tail : Longident.t -> string list = function
  | Lident name -> name :: tail
  | Ldot (prefix, name) -> longident_parts (name.txt :: tail) prefix.txt
  | Lapply _ -> []

(* The operations of these modules that read no ambient state. *)
let pure_sys_values =
  [
    "int_size";
    "word_size";
    "max_array_length";
    "max_string_length";
    "max_floatarray_length";
    "big_endian";
    "os_type";
    "unix";
    "win32";
    "cygwin";
    "backend_type";
    "ocaml_version";
    "opaque_identity";
    "Break";
    "sigkill";
  ]

(* The operations of these modules that reach the host. *)
let printf_operations =
  [ "printf"; "eprintf"; "fprintf"; "kfprintf"; "ifprintf"; "ikfprintf" ]

let format_operations =
  [
    "printf";
    "eprintf";
    "std_formatter";
    "err_formatter";
    "get_std_formatter";
    "get_err_formatter";
  ]

let filename_operations =
  [
    "temp_file";
    "open_temp_file";
    "get_temp_dir_name";
    "set_temp_dir_name";
    "temp_dir_name";
  ]

let arg_operations =
  [
    "parse";
    "parse_dynamic";
    "parse_and_expand";
    "read_arg";
    "read_arg0";
    "write_arg";
    "write_arg0";
    "usage";
    "current";
  ]

(* Whether a source at [path] may not name [names]. [qualified] names were
   written below [Stdlib]; a [module_reference] names the module itself. *)
let forbidden_reference ~path ~module_reference ~qualified names =
  match names with
  | "Effect" :: _ -> path <> io_handler
  | [ "Random"; "State"; operation ] when not module_reference ->
      operation = "make_self_init"
  | [ "Scanf"; ("sscanf" | "sscanf_format" | "format_from_string") ]
    when not module_reference ->
      false
  | name :: _ when List.mem name host_modules -> true
  | [
   ( "Sys" | "Printf" | "Format" | "Filename" | "Arg" | "Stdlib"
   | "Stdlib_upstream_compatible" );
  ] ->
      module_reference
  | "Sys" :: operation :: _ -> not (List.mem operation pure_sys_values)
  | "Printf" :: operation :: _ -> List.mem operation printf_operations
  | "Format" :: operation :: _ ->
      List.mem operation format_operations
      || List.exists
           (fun prefix -> String.starts_with ~prefix operation)
           [ "print_"; "set_formatter_"; "get_formatter_" ]
  | "Filename" :: operation :: _ -> List.mem operation filename_operations
  | "Arg" :: operation :: _ -> List.mem operation arg_operations
  | [ "Json_rpc" ] -> module_reference
  | [ "Json_rpc"; ("read_length" | "frame_header") ] -> true
  | [ name ] ->
      List.mem name channel_values
      || List.mem name channel_operations
      || (qualified && List.mem name call_names)
  | _ -> false

(* Whether a source at [path] may declare the external [name]. *)
let allowed_external ~path name =
  List.mem name compiler_primitives
  ||
  match path with
  | "lib/cranelift/cranelift.ml" ->
      List.mem name
        [
          "agx_cranelift_compile";
          "agx_cranelift_unary";
          "agx_cranelift_unary_call";
          "agx_cranelift_unary_size";
          "agx_cranelift_arena_unary";
          "agx_cranelift_arena_call";
        ]
  | "lib/word_select/word_select.ml" ->
      List.mem name [ "agx_word_select_compile"; "agx_word_select_call" ]
  | _ -> false

(* The types of the state that the processor retains, by file. *)
let retained_roots = function
  | "agda-oxide/semantics/elab/scope/session_entities.ml" -> [ "session" ]
  | "agda-oxide/lsp/lsp.ml" -> [ "t" ]
  | "agda-oxide/workspace/workspace.ml" -> [ "t"; "document" ]
  | _ -> []

let type_declarations structure =
  let declarations = Hashtbl.create 32 in
  List.iter
    (fun (item : Parsetree.structure_item) ->
      match item.pstr_desc with
      | Pstr_type (_, types) ->
          List.iter
            (fun (decl : Parsetree.type_declaration) ->
              Hashtbl.replace declarations decl.ptype_name.txt decl)
            types
      | _ -> ())
    structure;
  declarations

(* Reject a callback anywhere in the retained type [root] or in the types of
   the same file that it refers to. *)
let check_retained_root path declarations root =
  if not (Hashtbl.mem declarations root) then
    fail
      (Printf.sprintf "%s: retained state %s is missing from the I/O audit" path
         root);
  let visited = Hashtbl.create 16 in
  let visit iterator name =
    if not (Hashtbl.mem visited name) then (
      Hashtbl.add visited name ();
      Option.iter
        (iterator.Ast_iterator.type_declaration iterator)
        (Hashtbl.find_opt declarations name))
  in
  let callback location =
    fail_at path location ("retained state " ^ root ^ " cannot store a callback")
  in
  let retained =
    {
      Ast_iterator.default_iterator with
      typ =
        (fun iterator typ ->
          (match typ.Parsetree.ptyp_desc with
          | Parsetree.Ptyp_arrow _ -> callback typ.ptyp_loc
          | Parsetree.Ptyp_constr ({ txt = Lident name; _ }, _) ->
              visit iterator name
          | Parsetree.Ptyp_constr
              ( {
                  txt = Ldot (_, { txt = "loader" | "reader" | "console"; _ });
                  _;
                },
                _ ) ->
              callback typ.ptyp_loc
          | _ -> ());
          Ast_iterator.default_iterator.typ iterator typ);
    }
  in
  visit retained root

let check_retained_state path structure =
  match retained_roots path with
  | [] -> ()
  | roots ->
      List.iter (check_retained_root path (type_declarations structure)) roots

(* Reject each reference of a source to the host outside the I/O boundary, and
   callbacks in the state that the processor retains. *)
let check_io_boundary path =
  let reject location name =
    fail_at path location (name ^ " belongs at the production I/O boundary")
  in
  let reference ?(module_reference = false) (id : Longident.t Location.loc) =
    let original = longident_parts [] id.txt in
    let names, qualified =
      match original with
      | ("Stdlib" | "Stdlib_upstream_compatible") :: (_ :: _ as names) ->
          (names, true)
      | names -> (names, false)
    in
    if forbidden_reference ~path ~module_reference ~qualified names then
      reject id.loc (String.concat "." original)
  in
  let default = Ast_iterator.default_iterator in
  let visitor =
    {
      default with
      expr =
        (fun iterator expr ->
          (match expr.Parsetree.pexp_desc with
          | Parsetree.Pexp_ident id -> reference id
          | Parsetree.Pexp_apply
              ( {
                  Parsetree.pexp_desc =
                    Parsetree.Pexp_ident { txt = Lident name; loc };
                  _;
                },
                _ )
            when List.mem name call_names ->
              reject loc name
          | _ -> ());
          default.expr iterator expr);
      module_expr =
        (fun iterator expr ->
          (match expr.Parsetree.pmod_desc with
          | Parsetree.Pmod_ident id -> reference ~module_reference:true id
          | _ -> ());
          default.module_expr iterator expr);
      open_description =
        (fun iterator description ->
          reference ~module_reference:true description.Parsetree.popen_expr;
          default.open_description iterator description);
      typ =
        (fun iterator typ ->
          (match typ.Parsetree.ptyp_desc with
          | Parsetree.Ptyp_constr (id, _) -> reference id
          | _ -> ());
          default.typ iterator typ);
      type_extension =
        (fun iterator extension ->
          reference extension.Parsetree.ptyext_path;
          default.type_extension iterator extension);
      value_description =
        (fun iterator description ->
          List.iter
            (fun name ->
              if not (allowed_external ~path name) then
                reject description.Parsetree.pval_loc ("external " ^ name))
            description.pval_prim;
          default.value_description iterator description);
    }
  in
  let lexbuf = Lexing.from_string (read_file path) in
  Location.init lexbuf path;
  if suffix ".mli" path then visitor.signature visitor (Parse.interface lexbuf)
  else
    let structure = Parse.implementation lexbuf in
    visitor.structure visitor structure;
    check_retained_state path structure

let check_io_boundaries paths = List.iter check_io_boundary paths

(* [Depend] is the analysis of ocamldep, which Dune uses to choose the modules
   it links. A local module that shadows another file's is no reference. *)
let references path =
  let lexbuf = Lexing.from_string (read_file path) in
  Location.init lexbuf path;
  Depend.free_structure_names := Depend.String.Set.empty;
  Depend.add_implementation Depend.String.Map.empty
    (Parse.implementation lexbuf);
  Depend.String.Set.elements !Depend.free_structure_names

(* The compiler represents both [let open M in e] and [M.(e)] as
   [Pexp_open]. Only the qualified form starts at the module path.
   Parentheses around the entire expression can change [pexp_loc]. *)
let check_ocaml_imports path =
  let reject location =
    fail_at path location "qualify names instead of opening a module"
  in
  let default = Ast_iterator.default_iterator in
  let visitor =
    {
      default with
      open_declaration =
        (fun iterator opening ->
          if
            opening.popen_loc.loc_start <> opening.popen_expr.pmod_loc.loc_start
          then reject opening.popen_loc;
          default.open_declaration iterator opening);
      open_description = (fun _ opening -> reject opening.popen_loc);
    }
  in
  let lexbuf = Lexing.from_string (read_file path) in
  Location.init lexbuf path;
  if suffix ".mli" path then visitor.signature visitor (Parse.interface lexbuf)
  else visitor.structure visitor (Parse.implementation lexbuf)

(* Inspect each [open] at its own nesting depth. A directive inside
   a module argument cannot limit the names opened by the outer module.
   The ordinary directive parser distinguishes [using ()] from omission. *)
let check_agda_imports path =
  let tokens = Lex.scan (Source.of_string (read_file path)) in
  let cursor = Cursor.cursor_of tokens in
  let reject token =
    fail
      (Printf.sprintf "%s:%d:%d: Agda open requires an explicit using list" path
         (Lex.line tokens token) (Lex.column tokens token))
  in
  let rec scan pending =
    match Cursor.kind cursor with
    | Lex.End | Lex.Right_paren | Lex.Right_brace | Lex.Right_instance ->
        Option.iter reject pending
    | Lex.Left_paren | Lex.Left_brace | Lex.Left_instance ->
        ignore (Cursor.take cursor);
        Cursor.enter cursor;
        scan None;
        Cursor.leave cursor;
        if Cursor.kind cursor <> Lex.End then ignore (Cursor.take cursor);
        scan pending
    | Lex.Keyword when Cursor.word cursor "open" ->
        Option.iter reject pending;
        let token = Cursor.take cursor in
        ignore
          (Cursor.accept_keyword cursor "import"
          || Cursor.accept_keyword cursor "module");
        scan (Some token)
    | Lex.Keyword when Option.is_some pending ->
        let directive = Directives.directive cursor in
        if Option.is_none directive.using then Option.iter reject pending;
        scan None
    | kind ->
        if kind = Lex.Semicolon then Option.iter reject pending;
        ignore (Cursor.take cursor);
        scan pending
  in
  if Lex.has_errors tokens then fail (path ^ ": lexical error in Agda source");
  try scan None with
  | Concrete.Error diagnostic -> reject diagnostic.token
  | Concrete.Resource_exhausted -> fail (path ^ ": Agda import audit exhausted")

let check_imports path =
  if suffix ".agda" path then check_agda_imports path
  else check_ocaml_imports path
