include Options_flags

type cubical = Full | Erased

type t = {
  (* Assigned flags, newest first. *)
  assigned : (flag * bool) list;
  cubical : cubical option;
  (* The warning mode as the -W options and --exact-split left it. The other
     options that govern warnings apply when it is read. *)
  warnings : Warnings.mode;
  (* Warnings about the options themselves, newest first. *)
  option_warnings : (Warnings.name * string) list;
  verbosity : (string * int64) list;
  instance_search_depth : int;
  inversion_max_depth : int;
  termination_depth : int;
  (* Options outside the flags that agx does not implement, newest first. *)
  refused : string list;
}

let default =
  {
    assigned = [];
    cubical = None;
    warnings = Warnings.default;
    option_warnings = [];
    verbosity = [];
    instance_search_depth = 500;
    (* Upstream's default, as [Term.default_max_inversion_depth]. *)
    inversion_max_depth = 50;
    termination_depth = 1;
    refused = [];
  }

let assign flag value options =
  {
    options with
    assigned = (flag, value) :: List.remove_assoc flag options.assigned;
  }

let safe_defaults = assign Safe true default
let rewriting_defaults = assign Rewriting true default

let initial ~safe ~rewriting =
  if safe then
    if rewriting then assign Rewriting true safe_defaults else safe_defaults
  else if rewriting then rewriting_defaults
  else default

(* Flags are constant constructors, so comparing them is comparing integers.
   [List.assoc_opt] would call the runtime's polymorphic comparison for each
   assigned flag, on every read of an option. *)
let rec find_flag (flag : flag) = function
  | [] -> None
  | (assigned, value) :: rest ->
      if assigned = flag then Some value else find_flag flag rest

let rec raw_flag (flag : flag) = function
  | [] -> default_of flag
  | (assigned, value) :: rest ->
      if assigned = flag then value else raw_flag flag rest

let assigned options flag = find_flag flag options.assigned
let raw options flag = raw_flag flag options.assigned

(* Agda's [setDefault]: assign the value only to an unset flag. *)
let set_default flag value options =
  match assigned options flag with
  | None -> assign flag value options
  | Some _ -> options

(* Agda's [lensKeepDefault]: an unset flag stays unset when the value is its
   default. *)
let keep_default flag value options =
  match assigned options flag with
  | None when value = default_of flag -> options
  | _ -> assign flag value options

(* The value Agda's accessor reports (Agda.Interaction.Options.Base), where
   some options imply others. *)
let rec value options flag =
  match flag with
  | Erasure ->
      raw options Erasure
      || raw options Erase_record_parameters
      || assigned options Erased_matches = Some true
  | Erased_matches -> raw options Erased_matches && value options Erasure
  | Cohesion -> raw options Cohesion || raw options Flat_split
  | Import_sorts -> raw options Import_sorts && raw options Load_primitives
  | Require_unique_meta_solutions ->
      raw options Require_unique_meta_solutions
      && not (raw options Lossy_unification)
  | flag -> raw options flag

let safe options = value options Safe
let two_level options = value options Two_level
let cumulativity options = value options Cumulativity
let omega_in_omega options = value options Omega_in_omega

let cubical options =
  match options.cubical with
  | None -> `None
  | Some Full -> `Full
  | Some Erased -> `Erased

let without_k options = value options Without_k
let prop options = value options Prop
let guardedness options = value options Guardedness
let auto_inline options = value options Auto_inline
let level_universe options = value options Level_universe
let lossy_unification options = value options Lossy_unification

let require_unique_meta_solutions options =
  value options Require_unique_meta_solutions

let universe_polymorphism options = value options Universe_polymorphism
let import_sorts options = value options Import_sorts
let cubical_compatible options = value options Cubical_compatible
let sized_types options = value options Sized_types
let postfix_projections options = value options Postfix_projections
let irrelevant_projections options = value options Irrelevant_projections

let hidden_argument_puns options =
  assigned options Hidden_argument_puns = Some true

let qualified_instances options = value options Qualified_instances
let erasure options = value options Erasure
let cohesion options = value options Cohesion
let flat_split options = value options Flat_split
let erase_record_parameters options = value options Erase_record_parameters
let erased_matches options = value options Erased_matches
let projection_like options = value options Projection_like
let infer_absurd_clauses options = value options Infer_absurd_clauses
let rewriting options = value options Rewriting
let termination_check options = value options Termination_check
let positivity_check options = value options Positivity_check

let backtracking_instance_search options =
  value options Backtracking_instance_search

let instance_search_depth options = options.instance_search_depth
let inversion_max_depth options = options.inversion_max_depth
let termination_depth options = options.termination_depth
let has_verbosity options = options.verbosity <> []

let verbose options namespace level =
  Verbosity.enabled options.verbosity namespace level

let enable_cubical variant options =
  { options with cubical = Some variant }
  |> set_default Cubical_compatible true
  |> set_default Without_k true |> set_default Two_level true
  |> set_default Flat_split false
  |> set_default Erased_matches false

(* Agda's [renamedNoArgOption]: the old spelling still works and warns. *)
let renamed old replacement options =
  {
    options with
    option_warnings =
      ( Warnings.OptionRenamed,
        "Option --" ^ old ^ " is deprecated, please use --" ^ replacement
        ^ " instead" )
      :: options.option_warnings;
  }

(* Options without an argument whose effect is not a single flag. *)
let special options name =
  match name with
  | "safe" -> Some (assign Safe true options |> set_default Sized_types false)
  | "with-K" ->
      Some (assign Without_k false options |> keep_default Erased_matches true)
  | "without-K" ->
      Some
        (assign Without_k true options
        |> set_default Flat_split false
        |> set_default Erased_matches false)
  | "cubical-compatible" ->
      Some
        (assign Cubical_compatible true options
        |> set_default Without_k true
        |> set_default Flat_split false
        |> set_default Erased_matches false)
  | "cubical" -> Some (enable_cubical Full options)
  | "erased-cubical" -> Some (enable_cubical Erased options)
  | ("exact-split" | "no-exact-split") as name ->
      let on = name = "exact-split" in
      Some
        {
          (assign Exact_split on options) with
          warnings = Warnings.conform Warnings.exact_split on options.warnings;
        }
  | "experimental-lossy-unification" ->
      Some
        (renamed name "lossy-unification"
           (assign Lossy_unification true options))
  | "overlapping-instances" ->
      Some
        (renamed name "backtracking-instance-search"
           (assign Backtracking_instance_search true options))
  | "no-confluence-check" ->
      Some
        {
          options with
          refused =
            List.filter
              (fun option ->
                option <> "--local-confluence-check"
                && option <> "--confluence-check")
              options.refused;
        }
  | ("local-confluence-check" | "confluence-check" | "no-syntactic-equality") as
    name ->
      Some { options with refused = ("--" ^ name) :: options.refused }
  | _ -> None

(* A flag by its name, or its negation by the name after [no-]. *)
let switch options name =
  let find name = List.assoc_opt name switches in
  match find name with
  | Some flag -> Some (assign flag true options)
  | None when String.starts_with ~prefix:"no-" name ->
      find (String.sub name 3 (String.length name - 3))
      |> Option.map (fun flag -> assign flag false options)
  | None -> None

let removed =
  [
    "guardedness-preserving-type-constructors";
    "no-coverage-check";
    "no-sort-comparison";
    "subtyping";
    "no-subtyping";
  ]

(* Options with an argument, and how the argument is described. *)
let with_argument = function
  | "verbose" | "termination-depth" | "instance-search-depth"
  | "inversion-max-depth" ->
      Some "N"
  | "profile" -> Some "TYPE"
  | "warning" -> Some "FLAG"
  | _ -> None

(* An unknown flag, or one that turns off an error, is itself a warning. *)
let warning options flag =
  match Warnings.update flag options.warnings with
  | Ok warnings -> { options with warnings }
  | Error problem ->
      {
        options with
        option_warnings =
          (Warnings.WarningProblem, problem) :: options.option_warnings;
      }

let refuse spelling options =
  { options with refused = spelling :: options.refused }

let take_argument options name argument =
  let bounded ~least set =
    match int_of_string_opt argument with
    | Some depth when depth >= least -> set depth
    | _ -> refuse ("--" ^ name) options
  in
  match name with
  | "warning" -> Ok (warning options argument)
  | "verbose" -> (
      match Verbosity.set argument options.verbosity with
      | Set verbosity -> Ok { options with verbosity }
      | Too_large -> Ok (refuse "--verbose" options)
      | Malformed ->
          Error "argument to verbose should be on the form x.y.z:N or N")
  | "instance-search-depth" ->
      Ok
        (bounded ~least:0 (fun depth ->
             { options with instance_search_depth = depth }))
  | "inversion-max-depth" ->
      Ok
        (bounded ~least:0 (fun depth ->
             { options with inversion_max_depth = depth }))
  (* Agda counts a decrease or an increase up to this depth. *)
  | "termination-depth" ->
      Ok
        (bounded ~least:1 (fun depth ->
             { options with termination_depth = depth }))
  | _ -> Ok (refuse ("--" ^ name) options)

(* The name of a long option and what follows its [=]. *)
let split_long word =
  let body = String.sub word 2 (String.length word - 2) in
  match String.index_opt body '=' with
  | None -> (body, None)
  | Some split ->
      ( String.sub body 0 split,
        Some (String.sub body (split + 1) (String.length body - split - 1)) )

let missing_argument option kind =
  Error ("Option error: option `" ^ option ^ "' requires an argument " ^ kind)

(* The effect of an option that takes no argument. *)
let without_argument options name =
  match special options name with
  | Some _ as changed -> changed
  | None when name = "no-flat-split" -> None
  | None -> switch options name

let rec words options = function
  | [] -> Ok options
  (* As in Agda's [getOpt], [--] ends the options; no word may follow. *)
  | [ "--" ] -> Ok options
  | "--" :: word :: _ -> Error ("Bad option in pragma: " ^ word)
  | word :: rest when String.starts_with ~prefix:"--" word ->
      long_option options word rest
  | word :: rest when String.starts_with ~prefix:"-W" word ->
      short_option options word ~long:"warning" rest
  | word :: rest when String.starts_with ~prefix:"-v" word ->
      short_option options word ~long:"verbose" rest
  (* A lone dash is no option, as in Agda's [getOpt]. *)
  | word :: _ when String.length word > 1 && word.[0] = '-' ->
      Error ("Unrecognized option: " ^ word)
  | word :: _ -> Error ("Bad option in pragma: " ^ word)

and long_option options word rest =
  let name, argument = split_long word in
  match (without_argument options name, argument) with
  | Some options, None -> words options rest
  | Some _, Some _ ->
      Error ("Option error: option `--" ^ name ^ "' doesn't allow an argument")
  | None, _ -> (
      match (with_argument name, argument, rest) with
      | Some _, Some argument, rest | Some _, None, argument :: rest ->
          argument_words options name argument rest
      | Some kind, None, [] -> missing_argument ("--" ^ name) kind
      | None, _, _ when name = "syntactic-equality" ->
          words (refuse word options) rest
      | None, _, _ when name = "no-flat-split" ->
          Error "Option error: option `--no-flat-split' is ambiguous"
      | None, _, _ when List.mem name removed ->
          Error ("Option --" ^ name ^ " has been removed")
      | None, _, _ -> Error ("Unrecognized option: " ^ word))

(* [-W] and [-v] take the rest of the word or the next word. *)
and short_option options word ~long rest =
  match (String.sub word 2 (String.length word - 2), rest) with
  | "", argument :: rest -> argument_words options long argument rest
  | "", [] -> missing_argument word (Option.get (with_argument long))
  | argument, rest -> argument_words options long argument rest

and argument_words options name argument rest =
  match take_argument options name argument with
  | Ok options -> words options rest
  | Error _ as error -> error

let apply options pragma =
  match words { options with option_warnings = [] } pragma with
  | Ok options when value options Count_clusters ->
      Error "Cluster counting has not been enabled in this build of Agda."
  | Ok options ->
      Ok
        ({ options with option_warnings = [] }, List.rev options.option_warnings)
  | Error _ as error -> error

(* Agda's [checkPragmaOptions] makes these warnings follow the options that
   govern them. *)
let warning_mode options =
  let on = value options in
  options.warnings
  |> Warnings.conform [ TerminationIssue ] (on Termination_check)
  |> Warnings.conform [ NotStrictlyPositive ] (on Positivity_check)
  |> Warnings.conform Warnings.unsolved (not (on Allow_unsolved_metas))
  |> Warnings.conform Warnings.incomplete_match
       (not (on Allow_incomplete_matches))

(* Agda's [unsafePragmaOptions]. *)
let unsafe_settings options =
  let on = value options in
  List.filter_map
    (fun (unsafe, setting) -> if unsafe then Some setting else None)
    [
      (on Allow_unsolved_metas, "--allow-unsolved-metas");
      (on Allow_incomplete_matches, "--allow-incomplete-matches");
      (not (on Positivity_check), "--no-positivity-check");
      (not (on Termination_check), "--no-termination-check");
      (on Type_in_type, "--type-in-type");
      (on Omega_in_omega, "--omega-in-omega");
      (on Sized_types, "--sized-types");
      (on Injective_type_constructors, "--injective-type-constructors");
      (on Irrelevant_projections, "--irrelevant-projections");
      (on Experimental_irrelevance, "--experimental-irrelevance");
      (on Rewriting, "--rewriting");
      ( on Cubical_compatible && not (on Without_k),
        "--cubical-compatible and --with-K" );
      (on Without_k && on Flat_split, "--without-K and --flat-split");
      (on Cumulativity, "--cumulativity");
      (on Allow_exec, "--allow-exec");
      (not (on Load_primitives), "--no-load-primitives");
      (on Without_k && on Large_indices, "--without-K and --large-indices");
      ( on Large_indices && on Forced_argument_recursion,
        "--large-indices and --forced-argument-recursion" );
    ]

let unsafe options =
  match unsafe_settings options with
  | settings when safe options && settings <> [] ->
      let settings = List.sort_uniq String.compare settings in
      let words =
        List.concat_map (String.split_on_char ' ') settings |> List.length
      in
      Some
        ("[SafeFlagPragma] The --safe mode does not allow OPTIONS pragma"
        ^ (if words > 1 then "s " else " ")
        ^ String.concat " " settings)
  | _ -> None

(* Settings whose effect agx implements, or which cannot change what is
   accepted. The display and interaction flags are those that Agda ignores
   when deciding whether an interface must be rechecked
   ([recheckBecausePragmaOptionsChanged]). --sized-types only enables
   constructs that agx refuses separately, termination checking reads
   --guardedness, and --exact-split adds only benign warnings, which agx does
   not report. agx never drops the parameters of a defined function, so the
   only effect of --projection-like that it models is on overloaded
   projections made by applying a module. Like Agda's [termMutual] and
   [checkStrictlyPositive], --no-termination-check skips the termination
   check and --no-positivity-check its NotStrictlyPositive error; both
   remain unsafe. --allow-unsolved-metas affects
   the warning mode and remains unsafe. Unsolved goals and constraints
   always fail elaboration independently of warning settings. *)
let honoured = function
  | Auto_inline | Lossy_unification -> true
  | Safe | Allow_unsolved_metas | Without_k | Cubical_compatible | Sized_types
  | Guardedness | Level_universe | Universe_polymorphism | Import_sorts
  | Exact_split | Postfix_projections | Hidden_argument_puns | Show_implicit
  | Show_irrelevant | Show_identity_substitutions | Keep_pattern_variables
  | Print_pattern_synonyms | Caching | Main | Qualified_instances
  | Backtracking_instance_search | Prop | Erasure | Erased_matches
  | Erase_record_parameters | Projection_like | Rewriting | Two_level
  | Irrelevant_projections | Infer_absurd_clauses | Cumulativity
  | Omega_in_omega | Termination_check | Positivity_check | Cohesion
  | Flat_split ->
      true
  | Require_unique_meta_solutions ->
      (* In Agda 2.8.0, Conversion.compareAs consults this setting only for
         functions marked by INJECTIVE_FOR_INFERENCE (Rules.Decl). The
         global lossy shortcut is independent of that pragma. *)
      true
  | _ -> false

(* How to name a setting that agx refuses. *)
let spelling name value = (if value then "--" else "--no-") ^ name
let value_default flag = value default flag

let unsupported options =
  let changed () =
    List.find_map
      (fun (name, flag) ->
        let value = value options flag in
        (* Compare with the default as Agda's accessor reports it. *)
        if value = value_default flag || honoured flag then None
        else Some (spelling name value))
      switches
  in
  match changed () with
  | Some _ as changed -> changed
  | None -> (
      match List.rev options.refused with
      | first :: _ -> Some first
      | [] -> None)

(* Agda's [infectiveCoinfectiveOptions]. *)
type kind = Infective | Coinfective

let incompatible_import ~current ~imported name =
  let ordinary kind description active =
    let compatible =
      match kind with
      | Infective -> (not (active imported)) || active current
      | Coinfective -> (not (active current)) || active imported
    in
    (kind, description, compatible)
  in
  let flag flag options = value options flag in
  let cubical_compatible =
    (* With --with-K and without --safe, a --cubical-compatible module may
       import a module that uses --with-K. *)
    let compatible =
      (not (flag Cubical_compatible current))
      || flag Cubical_compatible imported
      || not
           (flag Without_k imported || flag Without_k current
          || flag Safe current)
    in
    (Coinfective, "--cubical-compatible", compatible)
  in
  let checks =
    [
      ordinary Coinfective "--safe" (flag Safe);
      ordinary Coinfective "--without-K" (flag Without_k);
      cubical_compatible;
      ordinary Coinfective "--no-universe-polymorphism" (fun options ->
          not (universe_polymorphism options));
      ordinary Coinfective "--no-cumulativity" (fun options ->
          not (flag Cumulativity options));
      ordinary Coinfective "--level-universe" (flag Level_universe);
      ordinary Infective "--cubical/--erased-cubical" (fun options ->
          Option.is_some options.cubical);
      ordinary Infective "--guarded" (flag Guarded);
      ordinary Infective "--prop" (flag Prop);
      ordinary Infective "--two-level" (flag Two_level);
      ordinary Infective "--rewriting" (flag Rewriting);
      ordinary Infective "--sized-types" (flag Sized_types);
      ordinary Infective "--guardedness" (flag Guardedness);
      ordinary Infective "--flat-split" (flag Flat_split);
      ordinary Infective "--polarity" (flag Polarity);
      ordinary Infective "--cohesion" (flag Cohesion);
      ordinary Infective "--erasure" (flag Erasure);
      ordinary Infective "--erased-matches" (flag Erased_matches);
    ]
  in
  List.find_map
    (fun (kind, description, compatible) ->
      if compatible then None
      else
        Some
          (match kind with
          | Infective ->
              "[InfectiveImport] Importing module " ^ name ^ " using the "
              ^ description ^ " flag from a module which does not."
          | Coinfective ->
              "[CoInfectiveImport] Importing module " ^ name ^ " not using the "
              ^ description ^ " flag from a module which does."))
    checks
