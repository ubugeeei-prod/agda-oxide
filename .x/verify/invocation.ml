(* The command line of verify, parsed into the action and its options. *)

type oracle_selection =
  | All_cases
  | Features of string option
  | Upstream_accepted
  | Upstream_rejected
  | Proof_controls

type oracle_scope = { selection : oracle_selection; jobs : int }

type action =
  | Help
  | All
  | Native
  | Proofs
  | Self
  | Check_rules
  | Feature_rules
  | Dump_rules
  | Javascript_rules
  | Upstream_accepted_rules
  | Upstream_rejected_rules
  | Feature_matrix
  | Fixtures
  | Oracle
  | Naming
  | Lines
  | Dependencies
  | Io_boundaries
  | Test_modules
  | Licenses

type t = {
  action : action;
  agda : string;
  mode : Native_build.verification;
  scope : oracle_scope;
}

type command =
  | Verify of t
  | Import_audit of string list
  | Io_audit of string list

let usage =
  "Usage: verify \
   <all|native|proofs|self|fixtures|oracle|naming|lines|dependencies|io-boundaries|test-modules|licenses> \
   [--agda PATH]\n\
   all, native, and proofs also accept [--full] [--no-cache].\n\
   oracle also accepts [--features [FILTER]] [--jobs N]: check only the owned\n\
   feature cases, optionally of one chapter (ch08, ch08_data_types, or\n\
   data_types), with at most N concurrent Agda processes (default 4).\n\
   oracle --upstream-accepted and oracle --upstream-rejected select one \
   upstream suite. oracle --proof-controls checks only the proof controls."

let default_scope = { selection = All_cases; jobs = 4 }

let action = function
  | "--help" | "help" -> Some Help
  | "all" -> Some All
  | "native" -> Some Native
  | "proofs" -> Some Proofs
  | "self" -> Some Self
  | "check-rules" -> Some Check_rules
  | "feature-rules" -> Some Feature_rules
  | "dump-rules" -> Some Dump_rules
  | "javascript-rules" -> Some Javascript_rules
  | "upstream-accepted-rules" -> Some Upstream_accepted_rules
  | "upstream-rejected-rules" -> Some Upstream_rejected_rules
  | "feature-matrix" -> Some Feature_matrix
  | "fixtures" -> Some Fixtures
  | "oracle" -> Some Oracle
  | "naming" -> Some Naming
  | "lines" -> Some Lines
  | "dependencies" -> Some Dependencies
  | "io-boundaries" -> Some Io_boundaries
  | "test-modules" -> Some Test_modules
  | "licenses" -> Some Licenses
  | _ -> None

(* The options after an action. [--full] and [--no-cache] apply to the
   actions that run native builds or proofs, and the selection options to
   the oracle. *)
let options name arguments =
  let supports_mode = List.mem name [ "all"; "native"; "proofs" ] in
  let oracle = name = "oracle" in
  let rec go agda (mode : Native_build.verification) scope = function
    | [] -> Some (agda, mode, scope)
    | "--agda" :: path :: rest -> go path mode scope rest
    | "--full" :: rest when supports_mode ->
        go agda (if mode = Uncached then Uncached else Full) scope rest
    | "--no-cache" :: rest when supports_mode -> go agda Uncached scope rest
    | "--features" :: filter :: rest
      when oracle && not (String.starts_with ~prefix:"--" filter) ->
        go agda mode { scope with selection = Features (Some filter) } rest
    | "--features" :: rest when oracle ->
        go agda mode { scope with selection = Features None } rest
    | "--upstream-accepted" :: rest when oracle ->
        go agda mode { scope with selection = Upstream_accepted } rest
    | "--upstream-rejected" :: rest when oracle ->
        go agda mode { scope with selection = Upstream_rejected } rest
    | "--proof-controls" :: rest when oracle ->
        go agda mode { scope with selection = Proof_controls } rest
    | "--jobs" :: jobs :: rest when oracle -> (
        match int_of_string_opt jobs with
        | Some jobs when jobs > 0 && jobs <= 64 ->
            go agda mode { scope with jobs } rest
        | _ -> None)
    | _ -> None
  in
  go "agda" Incremental default_scope arguments

let parse = function
  | "import-audit" :: (_ :: _ as paths) -> Some (Import_audit paths)
  | "io-audit" :: (_ :: _ as paths) -> Some (Io_audit paths)
  | name :: arguments -> (
      match (options name arguments, action name) with
      | Some (agda, mode, scope), Some action ->
          Some (Verify { action; agda; mode; scope })
      | _ -> None)
  | [] -> None
