module Rows = Dump_rows

type resource = Rows.resource = Output_bytes | Nesting

exception Resource_exhausted = Rows.Resource_exhausted

let dump ?(max_bytes = 1024 * 1024) ?(max_depth = 256) tokens syntax =
  if max_bytes < 0 || max_depth < 0 then
    invalid_arg "Lossless_dump: negative limit";
  let rows = Rows.create ~max_bytes ~max_depth tokens in
  Rows.row rows "agx-ir lossless v1";
  Token_dump.tree rows;
  Token_dump.diagnostics rows;
  (match syntax with
  | Some syntax -> Concrete_dump.file rows syntax
  | None -> Rows.row rows "concrete unavailable");
  Rows.contents rows

let render ?max_bytes ?max_depth syntax =
  dump ?max_bytes ?max_depth (Parse.tokens syntax) (Some syntax)

let render_tokens ?max_bytes ?max_depth tokens =
  dump ?max_bytes ?max_depth tokens None
