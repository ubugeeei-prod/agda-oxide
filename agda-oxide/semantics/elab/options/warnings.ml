include Warnings_names

type report = { warning : name; token : int; message : string }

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
