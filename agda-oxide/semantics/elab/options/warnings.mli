@@ portable

(** The warnings of Agda 2.8.0 and the warning mode of a module.

    The names, their order, and the sets below are those of
    [Agda.Interaction.Options.Warnings]. A module's mode says which warnings are
    reported and whether a reported warning is an error, which is what [-W] and
    [--warning] change. Some warnings are errors that Agda reports without
    stopping; they cannot be turned off. *)

(** One constructor for each of Agda's [WarningName]s, spelled as its flag. *)
type name =
  | OptionRenamed
  | WarningProblem
  | OverlappingTokensWarning
  | MisplacedAttributes
  | UnknownPolarity
  | UnknownAttribute
  | UnsupportedAttribute
  | MultipleAttributes
  | LibUnknownField
  | EmptyAbstract
  | EmptyConstructor
  | EmptyField
  | EmptyGeneralize
  | EmptyInstance
  | EmptyMacro
  | EmptyMutual
  | EmptyPostulate
  | EmptyPrimitive
  | EmptyPrivate
  | EmptyRewritePragma
  | EmptyWhere
  | EmptyPolarityPragma
  | HiddenGeneralize
  | InvalidCatchallPragma
  | InvalidConstructorBlock
  | InvalidCoverageCheckPragma
  | InvalidNoPositivityCheckPragma
  | InvalidNoUniverseCheckPragma
  | DuplicateRecordDirective
  | InvalidTerminationCheckPragma
  | MissingDataDeclaration
  | MissingDefinitions
  | NotAllowedInMutual
  | OpenImportAbstract
  | OpenImportPrivate
  | PolarityPragmasButNotPostulates
  | PragmaCompiled
  | PragmaNoTerminationCheck
  | ShadowingInTelescope
  | UnknownFixityInMixfixDecl
  | UnknownNamesInFixityDecl
  | UnknownNamesInPolarityPragmas
  | UselessAbstract
  | UselessInstance
  | UselessMacro
  | UselessPrivate
  | AbsurdPatternRequiresAbsentRHS
  | AsPatternShadowsConstructorOrPatternSynonym
  | PatternShadowsConstructor
  | CantGeneralizeOverSorts
  | ClashesViaRenaming
  | CoverageIssue
  | CoverageNoExactSplit
  | InlineNoExactSplit
  | DeprecationWarning
  | DuplicateUsing
  | FixingCohesion
  | FixingPolarity
  | FixingRelevance
  | FixityInRenamingModule
  | InvalidCharacterLiteral
  | UselessPragma
  | IllformedAsClause
  | InstanceArgWithExplicitArg
  | InstanceWithExplicitArg
  | InstanceNoOutputTypeName
  | InteractionMetaBoundaries
  | InversionDepthReached
  | ModuleDoesntExport
  | NotInScope
  | NotStrictlyPositive
  | ConstructorDoesNotFitInData
  | CoinductiveEtaRecord
  | UnsupportedIndexedMatch
  | OldBuiltin
  | BuiltinDeclaresIdentifier
  | PlentyInHardCompileTimeMode
  | PragmaCompileErased
  | PragmaCompileList
  | PragmaCompileMaybe
  | PragmaCompileUnparsable
  | PragmaCompileWrong
  | PragmaCompileWrongName
  | PragmaExpectsDefinedSymbol
  | PragmaExpectsUnambiguousConstructorOrFunction
  | PragmaExpectsUnambiguousProjectionOrFunction
  | NoMain
  | NotARewriteRule
  | RewriteLHSNotDefinitionOrConstructor
  | RewriteVariablesNotBoundByLHS
  | RewriteVariablesBoundMoreThanOnce
  | RewriteLHSReduces
  | RewriteHeadSymbolIsProjectionLikeFunction
  | RewriteHeadSymbolIsTypeConstructor
  | RewriteHeadSymbolContainsMetas
  | RewriteConstructorParametersNotGeneral
  | RewriteContainsUnsolvedMetaVariables
  | RewriteBlockedOnProblems
  | RewriteRequiresDefinitions
  | RewriteDoesNotTargetRewriteRelation
  | RewriteBeforeFunctionDefinition
  | RewriteBeforeMutualFunctionDefinition
  | ConfluenceCheckingIncompleteBecauseOfMeta
  | ConfluenceForCubicalNotSupported
  | RewriteMaybeNonConfluent
  | RewriteNonConfluent
  | RewriteAmbiguousRules
  | RewriteMissingRule
  | DuplicateRewriteRule
  | SafeFlagEta
  | SafeFlagInjective
  | SafeFlagNoCoverageCheck
  | SafeFlagNonTerminating
  | SafeFlagNoPositivityCheck
  | SafeFlagNoUniverseCheck
  | SafeFlagPolarity
  | SafeFlagPostulate
  | SafeFlagPragma
  | SafeFlagTerminating
  | SafeFlagWithoutKFlagPrimEraseEquality
  | TerminationIssue
  | TooManyArgumentsToSort
  | UnreachableClauses
  | UnsolvedConstraints
  | UnsolvedInteractionMetas
  | UnsolvedMetaVariables
  | UselessHiding
  | UselessInline
  | UselessPatternDeclarationForRecord
  | UselessPublic
  | UselessTactic
  | UserWarning
  | InvalidDisplayForm
  | UnusedVariablesInDisplayForm
  | RewritesNothing
  | WithClauseProjectionFixityMismatch
  | WithoutKFlagPrimEraseEquality
  | ConflictingPragmaOptions
  | WrongInstanceDeclaration
  | TooManyPolarities
  | TopLevelPolarity
  | CoInfectiveImport
  | InfectiveImport
  | DuplicateFields
  | TooManyFields
  | MissingTypeSignatureForOpaque
  | NotAffectedByOpaque
  | UnfoldingWrongName
  | UnfoldTransparentName
  | UselessOpaque
  | HiddenNotInArgumentPosition
  | InstanceNotInArgumentPosition
  | MacroInLetBindings
  | AbstractInLetBindings
  | FaceConstraintCannotBeHidden
  | FaceConstraintCannotBeNamed
  | CustomBackendWarning

val name : name -> string
(** The spelling of the flag, as in [-WnoUselessPragma]. *)

val of_name : string -> name option

val error : name -> bool
(** Agda's [errorWarnings]: non-fatal errors, which a module cannot accept. *)

type mode : immutable_data

val default : mode
(** Agda's usual warnings, not errors. *)

val enabled : mode -> name -> bool
(** Whether a warning is reported. *)

val as_errors : mode -> bool
(** Whether [--warning=error] is in effect. *)

val fatal : mode -> name -> bool
(** Whether reporting the warning stops the check: an enabled warning under
    [--warning=error]. Agda decides this when the warning is raised. *)

val update : string -> mode -> (mode, string) result
(** Apply the argument of one [-W] option. An unknown warning, or turning off a
    warning that is an error, leaves the mode unchanged and gives Agda's
    [WarningProblem] text. *)

val conform : name list -> bool -> mode -> mode
(** Enable the warnings when the option that governs them is on and disable them
    when it is off, as Agda does for [--exact-split] and its other
    [conformWarningsToOption] options. *)

val exact_split : name list
(** The warnings that [--exact-split] enables. *)

val unsolved : name list
(** The warnings that [--allow-unsolved-metas] disables. *)

val incomplete_match : name list
(** The warnings that [--allow-incomplete-matches] disables. *)

type report = { warning : name; token : int; message : string }
(** A warning that a check reported at a token of its module, with Agda's text
    for it. *)

val fold : (name -> 'a -> 'a) -> 'a -> 'a
(** Visit every warning name in Agda's order. *)

val builtin_declares_identifier : string -> bool
(** Whether a BUILTIN pragma declares a new identifier. Only these names can
    trigger [BuiltinDeclaresIdentifier] when the identifier exists. *)
