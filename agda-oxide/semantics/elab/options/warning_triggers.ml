(* What can raise a warning that agx does not decide. *)
type trigger =
  (* agx reports it, or Agda cannot raise it in a module that agx checks. *)
  | Decided
  (* Agda raises it only around one of these: a keyword, a pragma written as
     [{-# NAME], or a syntactic mark named below. *)
  | Around of string list
  (* It could arise anywhere. *)
  | Anywhere

let pragmas names = List.map Warning_marks.pragma names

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
      Around [ Warning_marks.attribute ]
  (* Raised where a tactic attribute is read, as in Agda's scope checker. *)
  | UselessTactic -> Decided
  | EmptyConstructor | InvalidConstructorBlock ->
      Around [ Warning_marks.lone_constructors ]
  (* [Signature_blocks.variables] checks the elaborated signature or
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
  | AbsurdPatternRequiresAbsentRHS -> Around [ Warning_marks.absurd ]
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
  | WithClauseProjectionFixityMismatch -> Around [ Warning_marks.dot_in_with ]

let decided warning = trigger Options.default warning = Decided

let refusal ?(declarations = []) ?(relevance_attributes = []) options tokens =
  let mode = Options.warning_mode options in
  if not (Warnings.as_errors mode) then None
  else
    let marks =
      Checked_marks.of_declarations tokens declarations relevance_attributes
      |> Warning_marks.find tokens
    in
    let site warning =
      match trigger options warning with
      | Decided -> None
      | Anywhere -> Some 0
      | Around keys -> List.find_map (fun key -> List.assoc_opt key marks) keys
    in
    Warnings.fold
      (fun warning found ->
        if Option.is_some found || not (Warnings.fatal mode warning) then found
        else Option.map (fun token -> (warning, token)) (site warning))
      None
