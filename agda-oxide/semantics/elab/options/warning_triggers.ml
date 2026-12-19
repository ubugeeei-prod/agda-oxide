(* What can raise a warning that agx does not decide. *)
type trigger =
  (* agx reports it, or Agda cannot raise it in a module that agx checks. *)
  | Decided
  (* Agda raises it only around one of these: a keyword, a pragma written as
     [{-# NAME], or a syntactic mark named below. *)
  | Around of string list
  (* It could arise anywhere. *)
  | Anywhere

let attribute = "@"
let dot = "."
let dot_in_with = ". with"
let absurd = "()"
let lone_constructors = "data _"
let pragmas names = List.map (fun name -> "{-# " ^ name) names

let trigger options (warning : Warnings.name) =
  match warning with
  (* Agda's errors: agx rejects what they report. *)
  | AbstractInLetBindings | CoInfectiveImport | ConstructorDoesNotFitInData
  | CoverageIssue | HiddenNotInArgumentPosition | InfectiveImport
  | InstanceNotInArgumentPosition | InvalidCharacterLiteral | MacroInLetBindings
  | MissingDataDeclaration | MissingDefinitions | NotAllowedInMutual
  | NotStrictlyPositive | OverlappingTokensWarning | PragmaCompiled
  | RewriteAmbiguousRules | RewriteMaybeNonConfluent | RewriteMissingRule
  | RewriteNonConfluent | SafeFlagEta | SafeFlagInjective
  | SafeFlagNoCoverageCheck | SafeFlagNonTerminating | SafeFlagNoPositivityCheck
  | SafeFlagNoUniverseCheck | SafeFlagPolarity | SafeFlagPostulate
  | SafeFlagPragma | SafeFlagTerminating | SafeFlagWithoutKFlagPrimEraseEquality
  | TerminationIssue | TooManyArgumentsToSort | TopLevelPolarity
  | UnsolvedConstraints | UnsolvedInteractionMetas | UnsolvedMetaVariables ->
      Decided
  (* Reported by [Declaration_warnings] from the syntax of each block. *)
  | EmptyAbstract | EmptyPrivate | EmptyInstance | EmptyMutual | EmptyPostulate
  | EmptyPrimitive | EmptyGeneralize | EmptyField | EmptyMacro | EmptyWhere
  | HiddenGeneralize | UselessAbstract | UselessPrivate | UselessInstance
  | OpenImportAbstract | OpenImportPrivate | UnknownNamesInFixityDecl
  | EmptyPolarityPragma | PolarityPragmasButNotPostulates
  | UnknownNamesInPolarityPragmas ->
      Decided
  (* Reported when a postulate reads the polarities of its pragma. *)
  | TooManyPolarities -> Decided
  (* Reported when a definition or field projection is registered.
     Instance constructor directives still have a separate refusal. *)
  | InstanceWithExplicitArg | WrongInstanceDeclaration -> Decided
  (* Reported for instance binders in function types, and refused for the
     other typed instance binders. *)
  | InstanceArgWithExplicitArg | InstanceNoOutputTypeName -> Decided
  (* A display form whose head is in scope is refused where agx reads it. *)
  | InvalidDisplayForm | UnusedVariablesInDisplayForm -> Decided
  (* Reported when a clause's variables are named, at its leaf or absurd
     split. *)
  | PatternShadowsConstructor -> Decided
  (* Check placement when grouping clauses and exactness at their leaves. *)
  | CoverageNoExactSplit | InvalidCatchallPragma -> Decided
  (* agx rejects a clause that no case reaches. Its case tree reaches other
     clauses than Agda's only when a literal split meets a dot pattern,
     which is refused there. *)
  | UnreachableClauses -> Decided
  (* [Pragmas] reports a misplaced OPTIONS pragma, an unknown display form
     head, and an INLINE pragma for an unknown name or one that is no
     function. It refuses the other pragmas that Agda resolves, where agx
     does not decide the outcome; it refuses or rejects the rest. *)
  | NotInScope | UselessPragma | PragmaExpectsDefinedSymbol
  | PragmaExpectsUnambiguousConstructorOrFunction
  | PragmaExpectsUnambiguousProjectionOrFunction | PragmaCompileWrongName ->
      Decided
  (* [Declaration_warnings] reports opaque blocks without effect and what
     they do not affect. [Declarations] reports an unfolding clause's
     transparent name, a name that is no unambiguous definition, and one
     that is not in scope. agx rejects a generalizable variable or a
     notation there, and an opaque or abstract definition without a type
     signature. *)
  (* [Heads.check_record] reports a repeated or unknown field of a record
     expression or update, or refuses an assignment there that it cannot
     scope check. A record built from modules is refused in
     [Declaration_warnings]. *)
  | DuplicateFields | TooManyFields -> Decided
  | NotAffectedByOpaque | UselessOpaque | UnfoldTransparentName
  | UnfoldingWrongName | MissingTypeSignatureForOpaque ->
      Decided
  (* Reported when a directive is applied, ModuleDoesntExport for each name
     it mentions that the module does not export. *)
  | DuplicateUsing | UselessHiding | FixityInRenamingModule | ModuleDoesntExport
    ->
      Decided
  (* Agda fixes the relevance only of constructors, which
     [Declaration_warnings] refuses. *)
  | FixingRelevance -> Decided
  (* Raised while reading options, which agx does as Agda does. *)
  | OptionRenamed | WarningProblem -> Decided
  (* [Pragmas.primitive] reports this when checking the declaration. *)
  | WithoutKFlagPrimEraseEquality -> Decided
  (* Agda 2.8.0 raises no DeprecationWarning. The options that can
     conflict all enable settings that agx refuses. *)
  | DeprecationWarning | LibUnknownField | NoMain | UselessInline
  | CustomBackendWarning | InteractionMetaBoundaries
  | ConfluenceForCubicalNotSupported | FaceConstraintCannotBeHidden
  | FaceConstraintCannotBeNamed | ConflictingPragmaOptions ->
      Decided
  (* [Rewriting] reports an illegal rewrite rule as Agda does. It refuses
     the rules that it does not decide: those with a constructor, primitive,
     or possibly projection-like head, with metavariables, or declared while
     a definition is pending. The confluence checks are refused options. *)
  | EmptyRewritePragma | NotARewriteRule | RewriteLHSNotDefinitionOrConstructor
  | RewriteVariablesNotBoundByLHS | RewriteVariablesBoundMoreThanOnce
  | RewriteLHSReduces | RewriteHeadSymbolIsProjectionLikeFunction
  | RewriteHeadSymbolIsTypeConstructor | RewriteHeadSymbolContainsMetas
  | RewriteConstructorParametersNotGeneral
  | RewriteContainsUnsolvedMetaVariables | RewriteBlockedOnProblems
  | RewriteRequiresDefinitions | RewriteDoesNotTargetRewriteRelation
  | RewriteBeforeFunctionDefinition | RewriteBeforeMutualFunctionDefinition
  | ConfluenceCheckingIncompleteBecauseOfMeta | DuplicateRewriteRule ->
      Decided
  (* Raised when injectivity inversion exceeds its depth, which happens only
     in an inversion loop on unsolvable constraints. *)
  | InversionDepthReached -> Decided
  | MisplacedAttributes | UnknownPolarity | UnknownAttribute
  | UnsupportedAttribute | MultipleAttributes
  | AsPatternShadowsConstructorOrPatternSynonym | FixingCohesion
  | FixingPolarity | PlentyInHardCompileTimeMode ->
      Around [ attribute ]
  (* Raised where a tactic attribute is read, as in Agda's scope checker. *)
  | UselessTactic -> Decided
  | EmptyConstructor | InvalidConstructorBlock -> Around [ lone_constructors ]
  (* [Declaration_blocks.variables] checks the elaborated signature or
     refuses unresolved generalization under fatal warnings. *)
  | CantGeneralizeOverSorts -> Decided
  | UselessMacro -> Around [ "macro" ]
  | InvalidCoverageCheckPragma -> Around (pragmas [ "NON_COVERING" ])
  | InvalidNoPositivityCheckPragma -> Around (pragmas [ "NO_POSITIVITY_CHECK" ])
  | InvalidNoUniverseCheckPragma -> Around (pragmas [ "NO_UNIVERSE_CHECK" ])
  | InvalidTerminationCheckPragma ->
      Around
        (pragmas
           [
             "TERMINATING"; "NON_TERMINATING"; "NO_TERMINATION_CHECK"; "MEASURE";
           ])
  | PragmaNoTerminationCheck -> Around (pragmas [ "NO_TERMINATION_CHECK" ])
  | DuplicateRecordDirective ->
      Around
        [
          "eta-equality";
          "no-eta-equality";
          "inductive";
          "coinductive";
          "pattern";
          "constructor";
        ]
  | CoinductiveEtaRecord -> Around [ "coinductive" ]
  | UselessPatternDeclarationForRecord -> Around [ "pattern" ]
  | ShadowingInTelescope | UnknownFixityInMixfixDecl -> Anywhere
  | AbsurdPatternRequiresAbsentRHS -> Around [ absurd ]
  | ClashesViaRenaming -> Around [ "renaming" ]
  | UselessPublic -> Around [ "public" ]
  (* Only a malformed final import alias raises this warning. Parse.import
     already rejects every target except a simple name and an underscore.
     Arguments and pattern variables named [as] are ordinary names. *)
  | IllformedAsClause -> Decided
  (* Constructor inlining that can change exactness is refused on the
     returning clause, or at the pragma when its target is unresolved. *)
  | InlineNoExactSplit -> Decided
  | UnsupportedIndexedMatch ->
      if Options.cubical_compatible options then Anywhere else Decided
  | OldBuiltin -> Decided
  | BuiltinDeclaresIdentifier -> Around (pragmas [ "BUILTIN" ])
  | PragmaCompileErased | PragmaCompileList | PragmaCompileMaybe
  | PragmaCompileUnparsable | PragmaCompileWrong ->
      Around (pragmas [ "COMPILE" ])
  | UserWarning -> Around (pragmas [ "WARNING_ON_USAGE" ])
  | RewritesNothing -> Around [ "rewrite" ]
  (* Raised only in the clauses of a with-function, which [with] or [rewrite]
     makes, when a projection is written postfix on one side. *)
  | WithClauseProjectionFixityMismatch -> Around [ dot_in_with ]

let decided warning = trigger Options.default warning = Decided

(* An open in an exporting module can re-export its names. Imports.select
   checks renamed names and their companion modules against retained exports.
   Separate module selections still need their own namespace checks. *)
let checked_positions tokens declarations relevance_attributes =
  let checked = Bytes.make (Lex.count tokens) '\000' in
  let mark token = Bytes.set checked token '\001' in
  (* A single parsed quantity on a signature binder or a field is
     neither an as-pattern nor an ignored or unknown attribute. *)
  let quantity (annotation : Parse.erasure) = mark annotation.at in
  let as_pattern name first =
    for token = name + 1 to first - 1 do
      if Lex.kind tokens token = Lex.At then mark token
    done
  in
  let rec parameter (binding : Parse.binding) =
    match binding with
    | { type_ = domain; pattern = None; tactic = None; erasure; _ } ->
        Option.iter quantity erasure;
        Option.iter signature domain
    | {
     names = [ name ];
     type_ = Some _;
     pattern = Some { form = Paren _; first; _ };
     tactic = None;
     _;
    } ->
        (* The parser separated the name from its record pattern. Only
           the separating at-sign belongs to this binding. *)
        as_pattern name first
    | _ -> ()
  and signature (type_ : Parse.expr) =
    match type_.form with
    | Pi (params, body) ->
        (* The parser retains the leading at-sign of a tactic separately
           from its arguments. Only a hidden Pi binder uses that tactic. *)
        List.iter
          (fun (p : Parse.binding) ->
            match p with
            | {
             visibility = Implicit;
             type_ = Some domain;
             tactic = Some t;
             pattern = None;
             erasure = None;
             irrelevant = false;
             _;
            } ->
                mark t.first;
                signature domain
            | _ -> parameter p)
          params;
        signature body
    | Erased_arrow (erasure, domain, body) ->
        quantity erasure;
        signature domain;
        signature body
    | Arrow (domain, body) ->
        signature domain;
        signature body
    | Absurd_lambda Explicit ->
        (* An absurd lambda has no clause body of its own. Mark just
           the parentheses and leave emptiness to the lambda checker. *)
        for token = type_.first to type_.last do
          if Lex.kind tokens token = Lex.Left_paren then mark token
        done
    | Paren inner -> signature inner
    | Raw_app arguments -> List.iter signature arguments
    | _ -> ()
  in
  (* An ellipsis inherits the parent's projection syntax. Its with-patterns
     cannot change that syntax. Separators in the parent's list of scrutinees
     also introduce no clause head. Mark only the corresponding bars. *)
  let rec separator token =
    if token >= 0 then
      match Lex.kind tokens token with
      | Bar -> mark token
      | kind when Lex.is_trivia kind -> separator (token - 1)
      | _ -> ()
  in
  let explicit_pattern (argument : Parse.expr) =
    match argument.form with
    | As (name, { form = Paren _; first; _ }) -> as_pattern name first
    | _ -> ()
  in
  (* A named hidden argument can bind the whole pattern too. Inspect
     only parsed clause patterns, leaving dot expressions alone. *)
  let rec clause_pattern (arg : Parse.expr) =
    let descend (pattern : Parse.expr) =
      match pattern.form with
      | Raw_app ({ form = Ident; _ } :: args) -> List.iter clause_pattern args
      | _ -> ()
    in
    match arg.form with
    | Braces { form = Named (_, pattern); _ } -> explicit_pattern pattern
    | Paren inner -> descend inner
    | As (_, { form = Paren inner; _ }) ->
        explicit_pattern arg;
        descend inner
    | _ -> ()
  in
  let with_separators (clause : Parse.clause) =
    (match clause.lhs.form with
    | Raw_app (_ :: arguments) ->
        (* A parsed explicit as-pattern is not an attribute. The
           pattern checker resolves the name in the clause's scope. *)
        List.iter clause_pattern arguments
    | Ellipsis ->
        List.iter
          (fun (pattern : Parse.expr) -> separator (pattern.first - 1))
          clause.with_patterns
    | _ -> ());
    match clause.withs with
    | [] -> ()
    | _ :: rest ->
        List.iter
          (fun (item : Parse.with_expr) ->
            separator (item.expression.first - 1))
          rest
  in
  (* Applied opens inside records and ordinary opens both route value
     selections through Imports.select. Keep explicit module selections
     undecided, including mixed renaming lists. *)
  let mark_renamings (directive : Parse.directive) =
    if
      directive.renaming <> []
      && List.for_all
           (fun (item : Parse.item) -> not item.module_)
           (Option.value directive.using ~default:[])
      && List.for_all
           (fun (r : Parse.rename) -> not r.from.module_)
           directive.renaming
    then
      List.iter (fun (r : Parse.rename) -> mark r.from.name) directive.renaming
  in
  let record body =
    (* Mark only the first occurrence of each directive class.
       A second occurrence still triggers DuplicateRecordDirective. *)
    let constructor = ref false and eta = ref false and inductive = ref false in
    let first seen token =
      if not !seen then mark token;
      seen := true
    in
    List.iter
      (fun (member : Parse.declaration) ->
        match member.decl with
        | Clause clause -> with_separators clause
        (* A record method has an ordinary checked signature. Its
           domain can itself be a function with an erased argument. *)
        | Signature { type_; tactic = None; _ } -> signature type_
        | Record_constructor _ -> first constructor member.token
        | Block (Instance_block, [ { decl = Record_constructor _; token; _ } ])
          ->
            first constructor token
        | Record_directive token -> (
            match Lex.text tokens token with
            | "inductive" -> first inductive token
            | "no-eta-equality" | "eta-equality" -> first eta token
            | _ -> ())
        | Open { directive; _ } | Import { opened = true; directive; _ } ->
            (* The record module re-exports these declarations. *)
            List.iter mark directive.public_keywords;
            mark_renamings directive
        | Block (Field, fields) ->
            List.iter
              (fun (field : Parse.declaration) ->
                match field.decl with
                | Signature { type_; erasure; tactic = None; _ } ->
                    Option.iter quantity erasure;
                    signature type_
                | _ -> ())
              fields
        | _ -> ())
      body
  in
  (* No right-hand side is present. Emptiness still needs checking. *)
  let rec bodyless (atom : Parse.expr) =
    match atom.form with
    | Absurd -> mark atom.first
    | Raw_app parts -> List.iter bodyless parts
    | Paren inner | Braces inner | Double_braces inner | Named (_, inner) ->
        bodyless inner
    | _ -> ()
  in
  let rec rhs (expr : Parse.expr) =
    match expr.form with
    | Absurd_lambda Explicit | Pi _ | Erased_arrow _ | Arrow _ -> signature expr
    | Raw_app args -> List.iter rhs args
    | Lambda (bindings, body) ->
        List.iter parameter bindings;
        rhs body
    | Ext_lambda (_, clauses) ->
        List.iter
          (fun (clause : Parse.lam_clause) ->
            List.iter explicit_pattern clause.patterns;
            match clause.body with
            | None -> List.iter bodyless clause.patterns
            | Some body -> rhs body)
          clauses
    | Paren body -> rhs body
    | Do (statements, Do_result body) ->
        (* A match before a bind arrow introduces a pattern. The action
           and any fallback clauses have their own attribute positions. *)
        List.iter
          (function
            | Parse.Do_match { pattern; _ } -> explicit_pattern pattern
            | _ -> ())
          statements;
        rhs body
    | _ -> ()
  in
  (* A signed prefix with plain arguments has no projection. For
     copatterns require the entire parent head verbatim. Nested
     ellipses inherit the head and introduce no fixity change. *)
  let rec plain_with name (parent : Parse.clause) body =
    let same (head : Parse.expr) =
      head.form = Ident && String.equal (Lex.text tokens head.first) name
    in
    let explicit (arg : Parse.expr) =
      match arg.form with Braces _ | Double_braces _ -> false | _ -> true
    in
    let unprojected arg = (not (explicit arg)) || arg.form = Ident in
    let plain args (child : Parse.clause) patterns =
      let simple (arg : Parse.expr) =
        match arg.form with Ident | Dot _ | Underscore -> true | _ -> false
      in
      let patterns = List.filter explicit patterns in
      child.withs = []
      && List.compare_lengths patterns args = 0
      && List.for_all (fun (a : Parse.expr) -> a.form = Ident) args
      && List.for_all simple patterns
    in
    let rec children original args = function
      | { Parse.decl = Clause child; _ } :: rest
        when child.with_patterns <> [] && child.rewrites = [] -> (
          match child.lhs.form with
          | Ellipsis -> children original args rest
          | Raw_app (head :: patterns) when same head ->
              if
                String.equal original (Parse.name_text tokens child.lhs)
                && (List.compare_lengths child.with_patterns parent.withs = 0
                   || List.for_all unprojected args)
                || plain args child patterns
              then (
                List.iter
                  (fun (p : Parse.expr) -> separator (p.first - 1))
                  child.with_patterns;
                children original args rest)
          | _ -> ())
      | _ -> ()
    in
    match parent.lhs.form with
    | Raw_app (head :: args)
      when same head && parent.with_patterns = [] && parent.rewrites = [] -> (
        match (parent.withs, body) with
        | [], { Parse.decl = Clause next; _ } :: rest ->
            plain_with name next rest
        | _ :: _, _ -> children (Parse.name_text tokens parent.lhs) args body
        | _ -> ())
    | _ -> ()
  in
  (* Declaration_order checks and seals the signature immediately after
     NON_TERMINATING. Only mark a single signature followed by a clause
     for that name. GHC value bindings are checked in Pragmas. *)
  let rec positions ?(pragmas = true) (body : Parse.declaration list) =
    match body with
    | [] -> ()
    | { decl = Signature { names = [ name ]; _ }; _ }
      :: ({ decl = Clause parent; _ } :: children as rest) ->
        plain_with (Lex.text tokens name) parent children;
        positions ~pragmas rest
    | { decl = Pragma; token } :: rest when pragmas ->
        (if
           String.starts_with ~prefix:"{-# COMPILE GHC " (Lex.text tokens token)
         then mark token
         else
           match rest with
           | { decl = Signature { names = [ name ]; _ }; _ }
             :: { decl = Clause clause; _ }
             :: _
             when String.equal (Lex.text tokens name)
                    (Lex.text tokens clause.lhs.first) ->
               mark token
           | _ -> ());
        positions rest
    | _ :: rest -> positions ~pragmas rest
  in
  let rec visit ~exports (declaration : Parse.declaration) =
    (match declaration.decl with
    | Clause clause -> (
        with_separators clause;
        match clause.where_ with
        | Some (Local_where body | Named_where { body; _ }) ->
            List.iter (visit ~exports:true) body
        | None -> ())
    | _ -> ());
    match declaration.decl with
    | Module { erasure; params; body; _ } ->
        Option.iter quantity erasure;
        List.iter parameter params;
        positions body;
        (* Anonymous modules also export through their enclosing scope. *)
        List.iter (visit ~exports:true) body
    | Block (Private, body) ->
        (* A module in a private block still exports its own
           members. The surrounding block does not. *)
        List.iter (visit ~exports:false) body
    | Block (Variable, body) ->
        (* A variable signature records its quantity when declared.
           Generalization still checks its sort and each use. *)
        List.iter
          (fun (item : Parse.declaration) ->
            match item.decl with
            | Signature { erasure; tactic = None; _ } ->
                Option.iter quantity erasure
            | _ -> ())
          body
    | Block (Opaque, body) ->
        positions ~pragmas:false body;
        (* Opacity changes unfolding. The same checks govern quantities in
           signatures and absurd lambdas in right-hand sides. *)
        List.iter
          (fun (item : Parse.declaration) ->
            match item.decl with
            | Signature _ | Clause _ -> visit ~exports item
            | _ -> ())
          body
    | Block (Macro, body) ->
        (* A simple definition gets an inferred signature. The declaration
           checker still checks its result type before registering it. *)
        let signature (item : Parse.declaration) =
          match item.decl with
          | Signature _ | Clause { lhs = { form = Ident; _ }; rhs = Some _; _ }
            ->
              true
          | _ -> false
        in
        if List.exists signature body then mark declaration.token
    | Block (Instance_block, body) -> List.iter (visit ~exports:false) body
    | Signature { type_; erasure; tactic; _ } ->
        if Option.is_none tactic then Option.iter quantity erasure;
        signature type_
    | Pattern_synonym _ -> mark declaration.token
    | Clause { lhs = { form = Ellipsis; first; last }; rhs = body; _ } ->
        Option.iter rhs body;
        (* The parser has distinguished an adjacent triple from a dotted
           term. Any projection in a with-pattern still has its own token. *)
        for token = first to last do
          mark token
        done
    | Clause { rhs = Some body; _ } -> rhs body
    | Clause
        {
          rhs = None;
          lhs = { form = Raw_app atoms; _ };
          withs = [];
          rewrites = [];
          _;
        } ->
        List.iter bodyless atoms
    | Data { signature = Some type_; _ } -> signature type_
    | Record { params; body; _ } ->
        List.iter parameter params;
        Option.iter record body
    | Import { opened = true; directive; _ }
    | Open { directive; _ }
    | Module_alias { directive; _ } ->
        (match declaration.decl with
        | Module_alias { erasure; params; _ } ->
            Option.iter quantity erasure;
            List.iter parameter params
        | (Import _ | Open _) when exports ->
            List.iter mark directive.public_keywords
        | _ -> ());
        mark_renamings directive
    | _ -> ()
  in
  List.iter mark relevance_attributes;
  positions declarations;
  List.iter (visit ~exports:true) declarations;
  fun token -> token < Bytes.length checked && Bytes.get checked token = '\001'

(* Each mark the source contains, with the first token that has it. *)
let marks tokens declarations relevance_attributes =
  let checked = checked_positions tokens declarations relevance_attributes in
  let found = ref [] in
  let add mark token =
    if not (List.mem_assoc mark !found) then found := (mark, token) :: !found
  in
  let count = Lex.count tokens in
  let rec next index =
    if index >= count then index
    else if Lex.is_trivia (Lex.kind tokens index) then next (index + 1)
    else index
  in
  let directive_list = ref (-1) in
  let bars = ref `Absent in
  for index = 0 to count - 1 do
    match Lex.kind tokens index with
    | Keyword | Name -> (
        let text = Lex.text tokens index in
        (* Tie each renaming list to its first source name. A later,
           unrelated directive must still be able to trigger a refusal. *)
        let resolved =
          match text with
          | "public" | "constructor" | "eta-equality" | "no-eta-equality"
          | "inductive" | "pattern" | "macro" ->
              checked index
          | "renaming" ->
              let left = next (index + 1) in
              Lex.kind tokens left = Left_paren && checked (next (left + 1))
          | _ -> false
        in
        if not resolved then add text index;
        match text with
        | "using" | "hiding" | "renaming" ->
            (* Empty directive lists are not absurd patterns. *)
            directive_list := next (index + 1)
        | "data" when Lex.kind tokens (next (index + 1)) = Underscore ->
            add lone_constructors index
        | _ -> ())
    | Pragma -> (
        let text = Lex.text tokens index in
        let words =
          String.split_on_char ' '
            (String.map
               (function '\n' | '\r' | '\t' -> ' ' | c -> c)
               (if String.length text >= 3 then
                  String.sub text 3 (String.length text - 3)
                else ""))
          |> List.filter (fun word -> word <> "")
        in
        match words with
        | [ "NON_TERMINATING"; "#-}" ] when checked index -> ()
        | "COMPILE" :: "GHC" :: _ :: "=" :: code :: _
          when code <> "type" && code <> "data" && code <> "#-}"
               && checked index ->
            ()
        | "BUILTIN" :: name :: _
          when not (Warnings.builtin_declares_identifier name) ->
            ()
        | word :: _ -> add ("{-# " ^ word) index
        | [] -> ())
    | Bar when !bars <> `Unchecked ->
        bars := if checked index then `Checked else `Unchecked
    | At when not (checked index) -> add attribute index
    (* A dot inside a qualified name follows a name directly. *)
    | Dot
      when (not (checked index))
           && (index = 0 || Lex.kind tokens (index - 1) <> Name) ->
        add dot index
    | Left_paren
      when index <> !directive_list
           && (not (checked index))
           && Lex.kind tokens (next (index + 1)) = Right_paren ->
        add absurd index
    | _ -> ()
  done;
  (match List.assoc_opt dot !found with
  | Some token
    when (!bars <> `Checked && List.mem_assoc "with" !found)
         || List.mem_assoc "rewrite" !found ->
      add dot_in_with token
  | _ -> ());
  !found

let refusal ?(declarations = []) ?(relevance_attributes = []) options tokens =
  let mode = Options.warning_mode options in
  if not (Warnings.as_errors mode) then None
  else
    let marks = marks tokens declarations relevance_attributes in
    Warnings.fold
      (fun warning found ->
        match found with
        | Some _ -> found
        | None when not (Warnings.fatal mode warning) -> None
        | None -> (
            match trigger options warning with
            | Decided -> None
            | Anywhere -> Some (warning, 0)
            | Around keys ->
                List.find_map
                  (fun key ->
                    Option.map
                      (fun token -> (warning, token))
                      (List.assoc_opt key marks))
                  keys))
      None
