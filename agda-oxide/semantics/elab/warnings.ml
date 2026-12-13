(* Agda.Interaction.Options.Warnings of Agda 2.8.0. *)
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

(* The position of each name in Agda's [Enum] order. *)
let index = function
  | OptionRenamed -> 0
  | WarningProblem -> 1
  | OverlappingTokensWarning -> 2
  | MisplacedAttributes -> 3
  | UnknownPolarity -> 4
  | UnknownAttribute -> 5
  | UnsupportedAttribute -> 6
  | MultipleAttributes -> 7
  | LibUnknownField -> 8
  | EmptyAbstract -> 9
  | EmptyConstructor -> 10
  | EmptyField -> 11
  | EmptyGeneralize -> 12
  | EmptyInstance -> 13
  | EmptyMacro -> 14
  | EmptyMutual -> 15
  | EmptyPostulate -> 16
  | EmptyPrimitive -> 17
  | EmptyPrivate -> 18
  | EmptyRewritePragma -> 19
  | EmptyWhere -> 20
  | EmptyPolarityPragma -> 21
  | HiddenGeneralize -> 22
  | InvalidCatchallPragma -> 23
  | InvalidConstructorBlock -> 24
  | InvalidCoverageCheckPragma -> 25
  | InvalidNoPositivityCheckPragma -> 26
  | InvalidNoUniverseCheckPragma -> 27
  | DuplicateRecordDirective -> 28
  | InvalidTerminationCheckPragma -> 29
  | MissingDataDeclaration -> 30
  | MissingDefinitions -> 31
  | NotAllowedInMutual -> 32
  | OpenImportAbstract -> 33
  | OpenImportPrivate -> 34
  | PolarityPragmasButNotPostulates -> 35
  | PragmaCompiled -> 36
  | PragmaNoTerminationCheck -> 37
  | ShadowingInTelescope -> 38
  | UnknownFixityInMixfixDecl -> 39
  | UnknownNamesInFixityDecl -> 40
  | UnknownNamesInPolarityPragmas -> 41
  | UselessAbstract -> 42
  | UselessInstance -> 43
  | UselessMacro -> 44
  | UselessPrivate -> 45
  | AbsurdPatternRequiresAbsentRHS -> 46
  | AsPatternShadowsConstructorOrPatternSynonym -> 47
  | PatternShadowsConstructor -> 48
  | CantGeneralizeOverSorts -> 49
  | ClashesViaRenaming -> 50
  | CoverageIssue -> 51
  | CoverageNoExactSplit -> 52
  | InlineNoExactSplit -> 53
  | DeprecationWarning -> 54
  | DuplicateUsing -> 55
  | FixingCohesion -> 56
  | FixingPolarity -> 57
  | FixingRelevance -> 58
  | FixityInRenamingModule -> 59
  | InvalidCharacterLiteral -> 60
  | UselessPragma -> 61
  | IllformedAsClause -> 62
  | InstanceArgWithExplicitArg -> 63
  | InstanceWithExplicitArg -> 64
  | InstanceNoOutputTypeName -> 65
  | InteractionMetaBoundaries -> 66
  | InversionDepthReached -> 67
  | ModuleDoesntExport -> 68
  | NotInScope -> 69
  | NotStrictlyPositive -> 70
  | ConstructorDoesNotFitInData -> 71
  | CoinductiveEtaRecord -> 72
  | UnsupportedIndexedMatch -> 73
  | OldBuiltin -> 74
  | BuiltinDeclaresIdentifier -> 75
  | PlentyInHardCompileTimeMode -> 76
  | PragmaCompileErased -> 77
  | PragmaCompileList -> 78
  | PragmaCompileMaybe -> 79
  | PragmaCompileUnparsable -> 80
  | PragmaCompileWrong -> 81
  | PragmaCompileWrongName -> 82
  | PragmaExpectsDefinedSymbol -> 83
  | PragmaExpectsUnambiguousConstructorOrFunction -> 84
  | PragmaExpectsUnambiguousProjectionOrFunction -> 85
  | NoMain -> 86
  | NotARewriteRule -> 87
  | RewriteLHSNotDefinitionOrConstructor -> 88
  | RewriteVariablesNotBoundByLHS -> 89
  | RewriteVariablesBoundMoreThanOnce -> 90
  | RewriteLHSReduces -> 91
  | RewriteHeadSymbolIsProjectionLikeFunction -> 92
  | RewriteHeadSymbolIsTypeConstructor -> 93
  | RewriteHeadSymbolContainsMetas -> 94
  | RewriteConstructorParametersNotGeneral -> 95
  | RewriteContainsUnsolvedMetaVariables -> 96
  | RewriteBlockedOnProblems -> 97
  | RewriteRequiresDefinitions -> 98
  | RewriteDoesNotTargetRewriteRelation -> 99
  | RewriteBeforeFunctionDefinition -> 100
  | RewriteBeforeMutualFunctionDefinition -> 101
  | ConfluenceCheckingIncompleteBecauseOfMeta -> 102
  | ConfluenceForCubicalNotSupported -> 103
  | RewriteMaybeNonConfluent -> 104
  | RewriteNonConfluent -> 105
  | RewriteAmbiguousRules -> 106
  | RewriteMissingRule -> 107
  | DuplicateRewriteRule -> 108
  | SafeFlagEta -> 109
  | SafeFlagInjective -> 110
  | SafeFlagNoCoverageCheck -> 111
  | SafeFlagNonTerminating -> 112
  | SafeFlagNoPositivityCheck -> 113
  | SafeFlagNoUniverseCheck -> 114
  | SafeFlagPolarity -> 115
  | SafeFlagPostulate -> 116
  | SafeFlagPragma -> 117
  | SafeFlagTerminating -> 118
  | SafeFlagWithoutKFlagPrimEraseEquality -> 119
  | TerminationIssue -> 120
  | TooManyArgumentsToSort -> 121
  | UnreachableClauses -> 122
  | UnsolvedConstraints -> 123
  | UnsolvedInteractionMetas -> 124
  | UnsolvedMetaVariables -> 125
  | UselessHiding -> 126
  | UselessInline -> 127
  | UselessPatternDeclarationForRecord -> 128
  | UselessPublic -> 129
  | UselessTactic -> 130
  | UserWarning -> 131
  | InvalidDisplayForm -> 132
  | UnusedVariablesInDisplayForm -> 133
  | RewritesNothing -> 134
  | WithClauseProjectionFixityMismatch -> 135
  | WithoutKFlagPrimEraseEquality -> 136
  | ConflictingPragmaOptions -> 137
  | WrongInstanceDeclaration -> 138
  | TooManyPolarities -> 139
  | TopLevelPolarity -> 140
  | CoInfectiveImport -> 141
  | InfectiveImport -> 142
  | DuplicateFields -> 143
  | TooManyFields -> 144
  | MissingTypeSignatureForOpaque -> 145
  | NotAffectedByOpaque -> 146
  | UnfoldingWrongName -> 147
  | UnfoldTransparentName -> 148
  | UselessOpaque -> 149
  | HiddenNotInArgumentPosition -> 150
  | InstanceNotInArgumentPosition -> 151
  | MacroInLetBindings -> 152
  | AbstractInLetBindings -> 153
  | FaceConstraintCannotBeHidden -> 154
  | FaceConstraintCannotBeNamed -> 155
  | CustomBackendWarning -> 156

let names =
  [
    OptionRenamed;
    WarningProblem;
    OverlappingTokensWarning;
    MisplacedAttributes;
    UnknownPolarity;
    UnknownAttribute;
    UnsupportedAttribute;
    MultipleAttributes;
    LibUnknownField;
    EmptyAbstract;
    EmptyConstructor;
    EmptyField;
    EmptyGeneralize;
    EmptyInstance;
    EmptyMacro;
    EmptyMutual;
    EmptyPostulate;
    EmptyPrimitive;
    EmptyPrivate;
    EmptyRewritePragma;
    EmptyWhere;
    EmptyPolarityPragma;
    HiddenGeneralize;
    InvalidCatchallPragma;
    InvalidConstructorBlock;
    InvalidCoverageCheckPragma;
    InvalidNoPositivityCheckPragma;
    InvalidNoUniverseCheckPragma;
    DuplicateRecordDirective;
    InvalidTerminationCheckPragma;
    MissingDataDeclaration;
    MissingDefinitions;
    NotAllowedInMutual;
    OpenImportAbstract;
    OpenImportPrivate;
    PolarityPragmasButNotPostulates;
    PragmaCompiled;
    PragmaNoTerminationCheck;
    ShadowingInTelescope;
    UnknownFixityInMixfixDecl;
    UnknownNamesInFixityDecl;
    UnknownNamesInPolarityPragmas;
    UselessAbstract;
    UselessInstance;
    UselessMacro;
    UselessPrivate;
    AbsurdPatternRequiresAbsentRHS;
    AsPatternShadowsConstructorOrPatternSynonym;
    PatternShadowsConstructor;
    CantGeneralizeOverSorts;
    ClashesViaRenaming;
    CoverageIssue;
    CoverageNoExactSplit;
    InlineNoExactSplit;
    DeprecationWarning;
    DuplicateUsing;
    FixingCohesion;
    FixingPolarity;
    FixingRelevance;
    FixityInRenamingModule;
    InvalidCharacterLiteral;
    UselessPragma;
    IllformedAsClause;
    InstanceArgWithExplicitArg;
    InstanceWithExplicitArg;
    InstanceNoOutputTypeName;
    InteractionMetaBoundaries;
    InversionDepthReached;
    ModuleDoesntExport;
    NotInScope;
    NotStrictlyPositive;
    ConstructorDoesNotFitInData;
    CoinductiveEtaRecord;
    UnsupportedIndexedMatch;
    OldBuiltin;
    BuiltinDeclaresIdentifier;
    PlentyInHardCompileTimeMode;
    PragmaCompileErased;
    PragmaCompileList;
    PragmaCompileMaybe;
    PragmaCompileUnparsable;
    PragmaCompileWrong;
    PragmaCompileWrongName;
    PragmaExpectsDefinedSymbol;
    PragmaExpectsUnambiguousConstructorOrFunction;
    PragmaExpectsUnambiguousProjectionOrFunction;
    NoMain;
    NotARewriteRule;
    RewriteLHSNotDefinitionOrConstructor;
    RewriteVariablesNotBoundByLHS;
    RewriteVariablesBoundMoreThanOnce;
    RewriteLHSReduces;
    RewriteHeadSymbolIsProjectionLikeFunction;
    RewriteHeadSymbolIsTypeConstructor;
    RewriteHeadSymbolContainsMetas;
    RewriteConstructorParametersNotGeneral;
    RewriteContainsUnsolvedMetaVariables;
    RewriteBlockedOnProblems;
    RewriteRequiresDefinitions;
    RewriteDoesNotTargetRewriteRelation;
    RewriteBeforeFunctionDefinition;
    RewriteBeforeMutualFunctionDefinition;
    ConfluenceCheckingIncompleteBecauseOfMeta;
    ConfluenceForCubicalNotSupported;
    RewriteMaybeNonConfluent;
    RewriteNonConfluent;
    RewriteAmbiguousRules;
    RewriteMissingRule;
    DuplicateRewriteRule;
    SafeFlagEta;
    SafeFlagInjective;
    SafeFlagNoCoverageCheck;
    SafeFlagNonTerminating;
    SafeFlagNoPositivityCheck;
    SafeFlagNoUniverseCheck;
    SafeFlagPolarity;
    SafeFlagPostulate;
    SafeFlagPragma;
    SafeFlagTerminating;
    SafeFlagWithoutKFlagPrimEraseEquality;
    TerminationIssue;
    TooManyArgumentsToSort;
    UnreachableClauses;
    UnsolvedConstraints;
    UnsolvedInteractionMetas;
    UnsolvedMetaVariables;
    UselessHiding;
    UselessInline;
    UselessPatternDeclarationForRecord;
    UselessPublic;
    UselessTactic;
    UserWarning;
    InvalidDisplayForm;
    UnusedVariablesInDisplayForm;
    RewritesNothing;
    WithClauseProjectionFixityMismatch;
    WithoutKFlagPrimEraseEquality;
    ConflictingPragmaOptions;
    WrongInstanceDeclaration;
    TooManyPolarities;
    TopLevelPolarity;
    CoInfectiveImport;
    InfectiveImport;
    DuplicateFields;
    TooManyFields;
    MissingTypeSignatureForOpaque;
    NotAffectedByOpaque;
    UnfoldingWrongName;
    UnfoldTransparentName;
    UselessOpaque;
    HiddenNotInArgumentPosition;
    InstanceNotInArgumentPosition;
    MacroInLetBindings;
    AbstractInLetBindings;
    FaceConstraintCannotBeHidden;
    FaceConstraintCannotBeNamed;
    CustomBackendWarning;
  ]

let name warning =
  (* Agda's flag is the constructor's name without its trailing underscore. *)
  match warning with
  | OptionRenamed -> "OptionRenamed"
  | WarningProblem -> "WarningProblem"
  | OverlappingTokensWarning -> "OverlappingTokensWarning"
  | MisplacedAttributes -> "MisplacedAttributes"
  | UnknownPolarity -> "UnknownPolarity"
  | UnknownAttribute -> "UnknownAttribute"
  | UnsupportedAttribute -> "UnsupportedAttribute"
  | MultipleAttributes -> "MultipleAttributes"
  | LibUnknownField -> "LibUnknownField"
  | EmptyAbstract -> "EmptyAbstract"
  | EmptyConstructor -> "EmptyConstructor"
  | EmptyField -> "EmptyField"
  | EmptyGeneralize -> "EmptyGeneralize"
  | EmptyInstance -> "EmptyInstance"
  | EmptyMacro -> "EmptyMacro"
  | EmptyMutual -> "EmptyMutual"
  | EmptyPostulate -> "EmptyPostulate"
  | EmptyPrimitive -> "EmptyPrimitive"
  | EmptyPrivate -> "EmptyPrivate"
  | EmptyRewritePragma -> "EmptyRewritePragma"
  | EmptyWhere -> "EmptyWhere"
  | EmptyPolarityPragma -> "EmptyPolarityPragma"
  | HiddenGeneralize -> "HiddenGeneralize"
  | InvalidCatchallPragma -> "InvalidCatchallPragma"
  | InvalidConstructorBlock -> "InvalidConstructorBlock"
  | InvalidCoverageCheckPragma -> "InvalidCoverageCheckPragma"
  | InvalidNoPositivityCheckPragma -> "InvalidNoPositivityCheckPragma"
  | InvalidNoUniverseCheckPragma -> "InvalidNoUniverseCheckPragma"
  | DuplicateRecordDirective -> "DuplicateRecordDirective"
  | InvalidTerminationCheckPragma -> "InvalidTerminationCheckPragma"
  | MissingDataDeclaration -> "MissingDataDeclaration"
  | MissingDefinitions -> "MissingDefinitions"
  | NotAllowedInMutual -> "NotAllowedInMutual"
  | OpenImportAbstract -> "OpenImportAbstract"
  | OpenImportPrivate -> "OpenImportPrivate"
  | PolarityPragmasButNotPostulates -> "PolarityPragmasButNotPostulates"
  | PragmaCompiled -> "PragmaCompiled"
  | PragmaNoTerminationCheck -> "PragmaNoTerminationCheck"
  | ShadowingInTelescope -> "ShadowingInTelescope"
  | UnknownFixityInMixfixDecl -> "UnknownFixityInMixfixDecl"
  | UnknownNamesInFixityDecl -> "UnknownNamesInFixityDecl"
  | UnknownNamesInPolarityPragmas -> "UnknownNamesInPolarityPragmas"
  | UselessAbstract -> "UselessAbstract"
  | UselessInstance -> "UselessInstance"
  | UselessMacro -> "UselessMacro"
  | UselessPrivate -> "UselessPrivate"
  | AbsurdPatternRequiresAbsentRHS -> "AbsurdPatternRequiresAbsentRHS"
  | AsPatternShadowsConstructorOrPatternSynonym ->
      "AsPatternShadowsConstructorOrPatternSynonym"
  | PatternShadowsConstructor -> "PatternShadowsConstructor"
  | CantGeneralizeOverSorts -> "CantGeneralizeOverSorts"
  | ClashesViaRenaming -> "ClashesViaRenaming"
  | CoverageIssue -> "CoverageIssue"
  | CoverageNoExactSplit -> "CoverageNoExactSplit"
  | InlineNoExactSplit -> "InlineNoExactSplit"
  | DeprecationWarning -> "DeprecationWarning"
  | DuplicateUsing -> "DuplicateUsing"
  | FixingCohesion -> "FixingCohesion"
  | FixingPolarity -> "FixingPolarity"
  | FixingRelevance -> "FixingRelevance"
  | FixityInRenamingModule -> "FixityInRenamingModule"
  | InvalidCharacterLiteral -> "InvalidCharacterLiteral"
  | UselessPragma -> "UselessPragma"
  | IllformedAsClause -> "IllformedAsClause"
  | InstanceArgWithExplicitArg -> "InstanceArgWithExplicitArg"
  | InstanceWithExplicitArg -> "InstanceWithExplicitArg"
  | InstanceNoOutputTypeName -> "InstanceNoOutputTypeName"
  | InteractionMetaBoundaries -> "InteractionMetaBoundaries"
  | InversionDepthReached -> "InversionDepthReached"
  | ModuleDoesntExport -> "ModuleDoesntExport"
  | NotInScope -> "NotInScope"
  | NotStrictlyPositive -> "NotStrictlyPositive"
  | ConstructorDoesNotFitInData -> "ConstructorDoesNotFitInData"
  | CoinductiveEtaRecord -> "CoinductiveEtaRecord"
  | UnsupportedIndexedMatch -> "UnsupportedIndexedMatch"
  | OldBuiltin -> "OldBuiltin"
  | BuiltinDeclaresIdentifier -> "BuiltinDeclaresIdentifier"
  | PlentyInHardCompileTimeMode -> "PlentyInHardCompileTimeMode"
  | PragmaCompileErased -> "PragmaCompileErased"
  | PragmaCompileList -> "PragmaCompileList"
  | PragmaCompileMaybe -> "PragmaCompileMaybe"
  | PragmaCompileUnparsable -> "PragmaCompileUnparsable"
  | PragmaCompileWrong -> "PragmaCompileWrong"
  | PragmaCompileWrongName -> "PragmaCompileWrongName"
  | PragmaExpectsDefinedSymbol -> "PragmaExpectsDefinedSymbol"
  | PragmaExpectsUnambiguousConstructorOrFunction ->
      "PragmaExpectsUnambiguousConstructorOrFunction"
  | PragmaExpectsUnambiguousProjectionOrFunction ->
      "PragmaExpectsUnambiguousProjectionOrFunction"
  | NoMain -> "NoMain"
  | NotARewriteRule -> "NotARewriteRule"
  | RewriteLHSNotDefinitionOrConstructor ->
      "RewriteLHSNotDefinitionOrConstructor"
  | RewriteVariablesNotBoundByLHS -> "RewriteVariablesNotBoundByLHS"
  | RewriteVariablesBoundMoreThanOnce -> "RewriteVariablesBoundMoreThanOnce"
  | RewriteLHSReduces -> "RewriteLHSReduces"
  | RewriteHeadSymbolIsProjectionLikeFunction ->
      "RewriteHeadSymbolIsProjectionLikeFunction"
  | RewriteHeadSymbolIsTypeConstructor -> "RewriteHeadSymbolIsTypeConstructor"
  | RewriteHeadSymbolContainsMetas -> "RewriteHeadSymbolContainsMetas"
  | RewriteConstructorParametersNotGeneral ->
      "RewriteConstructorParametersNotGeneral"
  | RewriteContainsUnsolvedMetaVariables ->
      "RewriteContainsUnsolvedMetaVariables"
  | RewriteBlockedOnProblems -> "RewriteBlockedOnProblems"
  | RewriteRequiresDefinitions -> "RewriteRequiresDefinitions"
  | RewriteDoesNotTargetRewriteRelation -> "RewriteDoesNotTargetRewriteRelation"
  | RewriteBeforeFunctionDefinition -> "RewriteBeforeFunctionDefinition"
  | RewriteBeforeMutualFunctionDefinition ->
      "RewriteBeforeMutualFunctionDefinition"
  | ConfluenceCheckingIncompleteBecauseOfMeta ->
      "ConfluenceCheckingIncompleteBecauseOfMeta"
  | ConfluenceForCubicalNotSupported -> "ConfluenceForCubicalNotSupported"
  | RewriteMaybeNonConfluent -> "RewriteMaybeNonConfluent"
  | RewriteNonConfluent -> "RewriteNonConfluent"
  | RewriteAmbiguousRules -> "RewriteAmbiguousRules"
  | RewriteMissingRule -> "RewriteMissingRule"
  | DuplicateRewriteRule -> "DuplicateRewriteRule"
  | SafeFlagEta -> "SafeFlagEta"
  | SafeFlagInjective -> "SafeFlagInjective"
  | SafeFlagNoCoverageCheck -> "SafeFlagNoCoverageCheck"
  | SafeFlagNonTerminating -> "SafeFlagNonTerminating"
  | SafeFlagNoPositivityCheck -> "SafeFlagNoPositivityCheck"
  | SafeFlagNoUniverseCheck -> "SafeFlagNoUniverseCheck"
  | SafeFlagPolarity -> "SafeFlagPolarity"
  | SafeFlagPostulate -> "SafeFlagPostulate"
  | SafeFlagPragma -> "SafeFlagPragma"
  | SafeFlagTerminating -> "SafeFlagTerminating"
  | SafeFlagWithoutKFlagPrimEraseEquality ->
      "SafeFlagWithoutKFlagPrimEraseEquality"
  | TerminationIssue -> "TerminationIssue"
  | TooManyArgumentsToSort -> "TooManyArgumentsToSort"
  | UnreachableClauses -> "UnreachableClauses"
  | UnsolvedConstraints -> "UnsolvedConstraints"
  | UnsolvedInteractionMetas -> "UnsolvedInteractionMetas"
  | UnsolvedMetaVariables -> "UnsolvedMetaVariables"
  | UselessHiding -> "UselessHiding"
  | UselessInline -> "UselessInline"
  | UselessPatternDeclarationForRecord -> "UselessPatternDeclarationForRecord"
  | UselessPublic -> "UselessPublic"
  | UselessTactic -> "UselessTactic"
  | UserWarning -> "UserWarning"
  | InvalidDisplayForm -> "InvalidDisplayForm"
  | UnusedVariablesInDisplayForm -> "UnusedVariablesInDisplayForm"
  | RewritesNothing -> "RewritesNothing"
  | WithClauseProjectionFixityMismatch -> "WithClauseProjectionFixityMismatch"
  | WithoutKFlagPrimEraseEquality -> "WithoutKFlagPrimEraseEquality"
  | ConflictingPragmaOptions -> "ConflictingPragmaOptions"
  | WrongInstanceDeclaration -> "WrongInstanceDeclaration"
  | TooManyPolarities -> "TooManyPolarities"
  | TopLevelPolarity -> "TopLevelPolarity"
  | CoInfectiveImport -> "CoInfectiveImport"
  | InfectiveImport -> "InfectiveImport"
  | DuplicateFields -> "DuplicateFields"
  | TooManyFields -> "TooManyFields"
  | MissingTypeSignatureForOpaque -> "MissingTypeSignatureForOpaque"
  | NotAffectedByOpaque -> "NotAffectedByOpaque"
  | UnfoldingWrongName -> "UnfoldingWrongName"
  | UnfoldTransparentName -> "UnfoldTransparentName"
  | UselessOpaque -> "UselessOpaque"
  | HiddenNotInArgumentPosition -> "HiddenNotInArgumentPosition"
  | InstanceNotInArgumentPosition -> "InstanceNotInArgumentPosition"
  | MacroInLetBindings -> "MacroInLetBindings"
  | AbstractInLetBindings -> "AbstractInLetBindings"
  | FaceConstraintCannotBeHidden -> "FaceConstraintCannotBeHidden"
  | FaceConstraintCannotBeNamed -> "FaceConstraintCannotBeNamed"
  | CustomBackendWarning -> "CustomBackendWarning"

type report = { warning : name; token : int; message : string }

let fold visit initial =
  List.fold_left (fun acc warning -> visit warning acc) initial names

let of_name text =
  List.find_opt (fun warning -> String.equal (name warning) text) names

(* A set of names, one bit per index. *)
type set = { low : int; middle : int; high : int }

let width = 60
let empty = { low = 0; middle = 0; high = 0 }

let word set i =
  match i / width with 0 -> set.low | 1 -> set.middle | _ -> set.high

let member set warning =
  let i = index warning in
  word set i land (1 lsl (i mod width)) <> 0

let with_word set i word =
  match i / width with
  | 0 -> { set with low = word }
  | 1 -> { set with middle = word }
  | _ -> { set with high = word }

let add set warning =
  let i = index warning in
  with_word set i (word set i lor (1 lsl (i mod width)))

let remove set warning =
  let i = index warning in
  with_word set i (word set i land lnot (1 lsl (i mod width)))

let of_list warnings = List.fold_left add empty warnings

let union a b =
  {
    low = a.low lor b.low;
    middle = a.middle lor b.middle;
    high = a.high lor b.high;
  }

let diff a b =
  {
    low = a.low land lnot b.low;
    middle = a.middle land lnot b.middle;
    high = a.high land lnot b.high;
  }

let all = of_list names

let errors =
  of_list
    [
      CoverageIssue;
      InvalidCharacterLiteral;
      MissingDefinitions;
      MissingDataDeclaration;
      NotAllowedInMutual;
      NotStrictlyPositive;
      ConstructorDoesNotFitInData;
      OverlappingTokensWarning;
      PragmaCompiled;
      SafeFlagPostulate;
      SafeFlagPragma;
      SafeFlagNonTerminating;
      SafeFlagTerminating;
      SafeFlagWithoutKFlagPrimEraseEquality;
      SafeFlagNoPositivityCheck;
      SafeFlagPolarity;
      SafeFlagNoUniverseCheck;
      SafeFlagEta;
      SafeFlagInjective;
      SafeFlagNoCoverageCheck;
      TerminationIssue;
      TooManyArgumentsToSort;
      UnsolvedMetaVariables;
      UnsolvedInteractionMetas;
      UnsolvedConstraints;
      InfectiveImport;
      CoInfectiveImport;
      RewriteNonConfluent;
      RewriteMaybeNonConfluent;
      RewriteAmbiguousRules;
      RewriteMissingRule;
      TopLevelPolarity;
      HiddenNotInArgumentPosition;
      InstanceNotInArgumentPosition;
      MacroInLetBindings;
      AbstractInLetBindings;
    ]

let error warning = member errors warning
let exact_split = [ CoverageNoExactSplit; InlineNoExactSplit ]

let unsolved =
  [ UnsolvedMetaVariables; UnsolvedInteractionMetas; UnsolvedConstraints ]

let incomplete_match = [ CoverageIssue ]

let usual =
  diff all
    (of_list (UnknownFixityInMixfixDecl :: ShadowingInTelescope :: exact_split))

type mode = { enabled : set; as_errors : bool }

let default = { enabled = usual; as_errors = false }
let enabled mode warning = member mode.enabled warning
let as_errors mode = mode.as_errors
let fatal mode warning = mode.as_errors && enabled mode warning

let conform warnings on mode =
  let warnings = of_list warnings in
  {
    mode with
    enabled =
      (if on then union mode.enabled warnings else diff mode.enabled warnings);
  }

(* Agda's [warningModeUpdate], with [prettyWarningModeError] and the hint
   that [WarningProblem] adds. *)
let update flag mode =
  let unknown text =
    Error ("Unknown warning flag: " ^ text ^ ". See --help=warning.")
  in
  match flag with
  | "error" -> Ok { mode with as_errors = true }
  | "noerror" -> Ok { mode with as_errors = false }
  | "all" -> Ok { mode with enabled = all }
  | "warn" -> Ok { mode with enabled = usual }
  | "ignore" -> Ok { mode with enabled = errors }
  | _ -> (
      match String.starts_with ~prefix:"no" flag with
      | false -> (
          match of_name flag with
          | Some warning -> Ok { mode with enabled = add mode.enabled warning }
          | None -> unknown flag)
      | true -> (
          let text = String.sub flag 2 (String.length flag - 2) in
          match of_name text with
          | None -> unknown text
          | Some warning when error warning ->
              Error
                ("You may only turn off benign warnings. The warning " ^ text
               ^ " is a non-fatal error and thus cannot be ignored. See \
                  --help=warning.")
          | Some warning ->
              Ok { mode with enabled = remove mode.enabled warning }))

(* The builtins that declare the name they bind, [isBuiltinNoDef]. *)
let declaring_builtins =
  [
    "SIZEUNIV";
    "SIZE";
    "SIZELT";
    "SIZESUC";
    "SIZEINF";
    "SIZEMAX";
    "CUBEINTERVALUNIV";
    "INTERVAL";
    "PARTIAL";
    "PARTIALP";
    "ISONE";
    "SUB";
    "IZERO";
    "IONE";
    "PROP";
    "TYPE";
    "STRICTSET";
    "PROPOMEGA";
    "SETOMEGA";
    "STRICTSETOMEGA";
    "LEVELUNIV";
  ]

let builtin_declares_identifier builtin = List.mem builtin declaring_builtins
