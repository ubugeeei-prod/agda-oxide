(** The command line of verify, parsed into the action and its options. *)

type command =
  | Verify of t
  | Import_audit of string list  (** The import audit of each named file. *)
  | Io_audit of string list  (** The I/O boundary audit of the named files. *)

and t = {
  action : action;
  agda : string;  (** The Agda program, ["agda"] unless [--agda] names one. *)
  mode : Native_build.verification;
      (** [Incremental] unless [--full] or [--no-cache]; [--no-cache] wins. *)
  scope : oracle_scope;
}

and action =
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
  | Lines  (** Check all authored sources against the final line limit. *)
  | Dependencies
  | Io_boundaries
  | Test_modules
      (** Check that a root of its stanza reaches each test module. *)
  | Licenses

and oracle_scope = { selection : oracle_selection; jobs : int }
(** What the oracle checks, with at most [jobs] concurrent Agda processes
    (between 1 and 64, by default 4). *)

and oracle_selection =
  | All_cases
  | Features of string option  (** Owned feature cases, of one chapter. *)
  | Upstream_accepted
  | Upstream_rejected
  | Proof_controls

val parse : string list -> command option
(** Parse the arguments after the program name. [None] is a usage error: no
    action, an unknown one, or an option the action does not accept. *)

val usage : string
(** The text that [Help] prints, and that a usage error prints on standard
    error. *)
