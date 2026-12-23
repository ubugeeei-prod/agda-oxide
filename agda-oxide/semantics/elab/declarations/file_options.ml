(* The options of a module come from the flags of the library file that owns
   it and then from the OPTIONS pragmas that begin its file, applied in order.
   Agda refuses an unsafe setting under --safe after each of them, so a later
   pragma cannot take it back. Problems with the library file are reported at
   the start of the module. *)

let refuse_unsupported (e : Session.state) token =
  Option.iter
    (fun option -> Session.unsupported e token ("option " ^ option))
    (Options.unsupported e.options)

let refuse_unsafe (e : Session.state) token =
  Option.iter (Session.fail e token) (Options.unsafe e.options)

(* Apply [flags], reporting at [token] and prefixing an error with [source]. *)
let set (e : Session.state) token ~source flags =
  match Options.apply e.options flags with
  | Error message -> Session.fail e token ("[OptionError] " ^ source ^ message)
  | Ok (options, warnings) ->
      List.iter
        (fun (warning, message) -> Session.warn e token warning message)
        warnings;
      e.options <- options

(* Return whether the library file has any flags. *)
let apply_library e = function
  | Session.No_library -> false
  | Session.Library_error message -> Session.fail e 0 message
  | Session.Library { file; flags } ->
      set e 0 ~source:(file ^ ": ") flags;
      refuse_unsafe e 0;
      flags <> []

(* [--html-syntax] is Ag2O's own: the lexer has already read it
   and turned on markup, and it changes nothing else. It is
   only an option of a file's leading pragmas; a library file
   or a later pragma that names it gets Agda's treatment. *)
let is_checking_option word = word <> "--html-syntax"

(* Return the last OPTIONS pragma among the pragmas that begin the file. *)
let apply_leading (e : Session.state) declarations =
  let rec apply last = function
    | { Parse.decl = Parse.Pragma; token } :: rest -> (
        match Pragma_text.(words (body e token)) with
        | "OPTIONS" :: words ->
            set e token ~source:"" (List.filter is_checking_option words);
            e.leading_options <- token :: e.leading_options;
            refuse_unsafe e token;
            apply (Some token) rest
        | _ -> apply last rest)
    | _ -> last
  in
  apply None declarations

let refuse_undecided_warnings (e : Session.state) file =
  Option.iter
    (fun (warning, token) ->
      Session.unsupported e token
        ("--warning=error, as agx does not decide the warning "
       ^ Warnings.name warning))
    (Warning_triggers.refusal ~declarations:(Parse.declarations file)
       ~relevance_attributes:(Parse.relevance_attributes file)
       e.options e.tokens)

let apply e ~library file =
  let leading =
    match Parse.header file with
    | Some _ -> Parse.preamble file
    | None -> Parse.declarations file
  in
  let has_library_flags = apply_library e library in
  (match apply_leading e leading with
  | Some token -> refuse_unsupported e token
  | None -> if has_library_flags then refuse_unsupported e 0);
  refuse_undecided_warnings e file
