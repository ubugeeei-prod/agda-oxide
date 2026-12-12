val render :
  verification:Json.t -> compatibility:Json.t -> serial:string -> string
(** Render the README snapshot from verification metadata, a clean pinned
    compatibility report, and paired serial-check samples in CSV format. When
    present, fixture counts must reconcile with the report summary. Incomplete
    checks are displayed separately from accepted modules. *)
