(** Agda's Unicode input method: the abbreviations an editor expands after a
    leader key, such as [\to] for [→] and [\bN] for [ℕ].

    The table is Agda 2.8.0's [agda-input-translations], in its order, followed
    by the common TeX names Agda inherits from Emacs. A key with several
    candidates lists them as Agda's Emacs mode cycles through them. This is the
    one source of the table: the language server serves it and editor setup
    embeds {!json}. *)

val leader : string
(** The key that starts an abbreviation, a backslash. *)

val count : unit -> int
(** The number of keys, with the TeX names. The table is decoded on first use. *)

val candidates : string -> string list
(** The translations of a key without its leader, first the default; empty for
    an unknown key. *)

val first : string -> string option
(** The default translation of a key. *)

val entries : unit -> (string * string list) list
(** Every key with its candidates, in the table's order. *)

val json : unit -> Json.t
(** [{ "leader": "\\", "abbreviations": { key: first }, "candidates": { key: [candidates] } }],
    keys in the table's order. This is the protocol's [ag2o/abbreviations]
    result. *)
