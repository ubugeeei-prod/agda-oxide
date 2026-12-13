(** The pinned compatibility fixtures that [.x/fixtures/manifest.json] records.

    [read] and [parse] give the corpus collector and the verification driver the
    same typed entries. A parsed fixture satisfies every invariant documented on
    its fields, so consumers do not check them again. *)

type fixture = {
  name : string;
      (** Unique, nonempty, lowercase [snake_case], and never [results]. *)
  path : string;  (** A unique relative checkout below [.x/fixtures/git/]. *)
  release : string;  (** The upstream release the revision belongs to. *)
  revision : string;  (** The pinned commit, as an {!object_id}. *)
  oracle_version : string;
      (** The upstream Agda version that checks the entrypoints. *)
  notices : (string * string) list;
      (** At least one reviewed license file, with its SHA-256 digest. *)
  entrypoints : string list;  (** Files the upstream oracle checks. *)
  includes : string list;  (** Include directories for the upstream oracle. *)
  flags : string list;  (** Upstream Agda flags for the entrypoints. *)
  coverage_roots : string list;
      (** Nonempty relative directories, or a single [.] for the whole checkout. *)
  coverage_extensions : string list;
      (** A nonempty selection of source suffixes, defaulting to [.agda]. *)
  coverage_includes : string list;
      (** Relative include directories for the native corpus: [coverage_include]
          when present, otherwise [include]. *)
}

val path : string
(** The manifest, relative to the repository root. *)

val read : unit -> string
(** The manifest's bytes. Raise [Failure] past 256 KiB and [Sys_error] when the
    file cannot be read. *)

val parse : string -> (fixture list, string) result
(** The nonempty fixture list of a schema 1 manifest, in manifest order. An
    error names the first invalid field, a duplicate name or path, or the JSON
    failure. *)

(** {1 Shared syntax} *)

val source_extensions : string list
(** Supported source suffixes, including those that may be imported. *)

val coverage_extensions : Json.t -> string list option
(** Read the optional [coverage_extensions] field of a manifest or report entry.
    Reject empty, repeated or unsupported suffixes. Older entries without this
    field select only [.agda]. *)

val relative_path : string -> bool
(** A slash-separated relative path without empty, [.], [..], or [.git]
    components, control bytes, or backslashes. *)

val object_id : string -> bool
(** A lowercase hexadecimal SHA-1 or SHA-256 digest. *)
