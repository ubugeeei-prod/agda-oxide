(** Dune rules for the fixture checks under [.x/fixtures], generated from the
    case inventories. The rules are returned as text; a rejected inventory
    yields no partial rules. *)

val feature : Feature_case.case list -> (string, string) result
(** One ag2o run per owned feature case, depending on the case and the siblings
    it imports, and one parity and snapshot check per chapter with cases. Fails
    when a case imports a missing sibling. *)

val dump :
  features:Feature_case.case list ->
  owned:string list ->
  (string, string) result
(** The lossless, semantic, and AOT dumps of each feature case and of each other
    owned fixture, given by its path below [.x/fixtures/owned]. One rule per
    fixture runs the three checks in a shared sandbox, using snapshots below
    [.snap/<kind>/<group>/], where a group is a feature chapter or an owned
    directory. A feature case depends on the siblings it imports; any other
    fixture on the sources of its directory, which it may import. *)

val javascript : string list -> string
(** One JavaScript conformance run per Agda module, given by its path from the
    workspace root. Each run checks and compiles the module to JavaScript, runs
    it under Node and compares its closed values with the evaluator, then
    compares the report with the snapshot
    [.snap/javascript/<group>/<name>.snap]. The group of a playground example is
    its chapter and that of an owned fixture is [owned]. *)

val upstream : arguments:('a -> string) -> 'a Upstream_case.t list -> string
(** One outcome check per upstream case. [arguments] renders the expected
    outcome as the final arguments of the check. *)

val upstream_test_directory : string
(** The upstream Agda test suite, relative to [.x/fixtures]. *)
