module Agda = Agda_scan
module Markup = Markup_scan
include Tokens

(* {1 Scanning} *)

let finish tokens =
  Markup.finish_markup tokens;
  close_ranges tokens

let scan ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source =
  let tokens =
    create ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source
  in
  (* Only the leading pragmas can enable markup. After them, a source
     without markup runs the Agda scanner alone, with no mode check. *)
  while (not (at_end tokens)) && tokens.leading do
    Markup.scan_one tokens
  done;
  if tokens.markup then
    while not (at_end tokens) do
      Markup.scan_one tokens
    done
  else Agda.scan_remaining tokens;
  finish tokens

let scan_literate ~path ?max_bytes ?max_tokens ?max_depth ?max_diagnostics
    source =
  match Literate.format_of_path path with
  | None -> scan ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source
  | Some format ->
      let tokens =
        create ?max_bytes ?max_tokens ?max_depth ?max_diagnostics source
      in
      Literate.scan tokens format;
      finish tokens

let source_suffixes = Literate.source_suffixes
let source_suffix = Literate.source_suffix

(* {1 Literals} *)

type literal = Literals.literal = Text of string | Scalar of int

let[@zero_alloc] natural tokens index = Numerals.natural tokens index
let literal = Literals.literal
