val render :
  verification:Json.t -> compatibility:Json.t -> serial:string -> string
(** Render the README snapshot from verification metadata, a clean pinned
    compatibility report, and paired serial-check samples in CSV format. When
    present, fixture counts must reconcile with the report summary. Incomplete
    checks are displayed separately from accepted modules. Each serial pair must
    include one before and one after sample in slots 1 and 2, in either order.
    CSV row order does not determine the execution order. *)
