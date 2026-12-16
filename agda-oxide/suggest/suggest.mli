(** The optional language-model suggester for goals and errors, as values.

    The suggester is off unless the user configures a provider command. This
    library parses that configuration, builds the request a provider reads on
    its standard input, and parses the reply it writes on its standard output.
    It performs no I/O: the executable root runs the command. A request carries
    only what the configuration enables. Suggested terms are proposals; the
    caller checks each one with [Fill.check_texts] and offers only those the
    checker accepts. An explanation is never checked and must be shown as
    unverified. See README.md for the wire format. *)

(** {1 Configuration} *)

type config = {
  program : string;  (** The provider command, found on the search path. *)
  arguments : string list;
  model : string option;  (** Passed to the provider unchanged. *)
  send_context : bool;  (** Include the goal's context. Default true. *)
  send_source : bool;
      (** Include the source lines around the goal. Default false. *)
  source_lines : int;  (** Lines before and after the goal, at most 40. *)
  timeout : float;  (** Seconds, at most 60. Default 20. *)
  max_suggestions : int;  (** At most 16. Default 5. *)
}

val parse_config : Json.t option -> (config option, string) result
(** Read the [suggest] member of the client's [ag2o] initialization options.
    Absent or [null] disables the suggester. A malformed or out-of-range value
    is an error, and the suggester stays disabled. *)

(** {1 Requests} *)

type task =
  | Fill  (** Propose terms for a goal. *)
  | Explain  (** Explain a goal or an error in prose. *)

type entry = { name : string; type_ : string }

type subject = {
  goal_type : string option;  (** The goal's type as the checker prints it. *)
  context : entry list;  (** Outermost first. Sent only with [send_context]. *)
  source : string option;
      (** Lines around the position. Sent only with [send_source]. *)
  diagnostic : string option;  (** The checker's message at the position. *)
  rejected : (string * string) list;
      (** Proposals already refused, with the checker's reasons. *)
}

val max_request_bytes : int
(** 256 KiB. *)

val request : config -> task -> subject -> string
(** The JSON object a provider reads, at most [max_request_bytes]. Fields the
    configuration does not enable are omitted, and long texts are cut. *)

(** {1 Replies} *)

type reply = {
  suggestions : string list;  (** At most [max_suggestions], each nonempty. *)
  explanation : string option;
}

val max_reply_bytes : int
(** 1 MiB. *)

val parse_reply : config -> string -> (reply, string) result
(** Read the provider's standard output. Suggestions that are empty, longer than
    4 KiB, or span several lines are dropped. *)

(** {1 Running a provider} *)

type invocation = {
  program : string;
  arguments : string list;
  input : string;
  timeout : float;
  output_limit : int;
}

type provider = invocation -> (string, string) result
(** Run a command with [input] on its standard input and return its standard
    output, or a message for a command that could not start, failed, or timed
    out. The executable root implements it. *)

val invocation : config -> string -> invocation
(** The command for one request, with [max_reply_bytes] of output. *)
