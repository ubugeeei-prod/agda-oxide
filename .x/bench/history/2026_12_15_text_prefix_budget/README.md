# Bounded text prefix lookup

Compare `03c3fac61` with the same revision plus
[the prefix budget repair](../../../decisions/1486_text_prefix_budget.md).
Both builds used OxCaml 5.4.0+ox and Dune 3.22.2 in release mode on an
Apple M5 Pro with macOS 26.4.1.

Each process constructs the source before timing and warms up with 1,000
lookups. Seven process pairs per workload alternate their order. The table
gives per-lookup medians from `Sys.time` and `Gc.allocated_bytes`. Every
workload returns the same offsets and checksums on both builds.

| Lookup | Iterations | Byte offset | CPU ns, base → candidate | Managed bytes, base → candidate |
| --- | ---: | ---: | ---: | ---: |
| Third line of a short CRLF document | 1,000,000 | 40 | 79.3 → 40.6 | 144 → 16 |
| ASCII column near the 4 KiB budget | 30,000 | 4,090 | 11,387.1 → 955.0 | 144 → 16 |
| Mixed ASCII, BMP, and supplementary scalars | 30,000 | 3,584 | 6,366.5 → 5,932.6 | 144 → 16 |
| Supplementary scalar ending at the budget | 1,000,000 | 4 | 10.5 → 9.5 | 144 → 16 |

[All 56 samples](samples.csv). The saved result is the only per-lookup
allocation in the candidate.

The reproduction uses a one-byte budget and a source of length two.
At column 1, the baseline returns `Some 1` for `"\\xc2x"` and `None`
for `"\\xc2\\xa2"`. At the start of line 1 it likewise returns
`Some 1` for `"\\rX"` and `None` for `"\\r\\n"`. The candidate
returns `None` in all four cases. Tests cover the byte budgets that
decide each case and the recovery of malformed sequences established
within the budget.

## Reproduction

Build `lib/text_index/index.cmxa` with Dune in release mode. Compile the
following source with `ocamlopt -O3` against the resulting `source.cmxa`,
`utf8.cmxa`, `scan.cmxa`, and `index.cmxa`, in that order. Add each
library's `.objs/byte` and `.objs/native` directories to the include path.
Run with the workload name and iteration count.

```ocaml
let fixture = function
  | "near" ->
      (String.concat "" (List.init 16 (fun _ -> "line in an edit\r\n")), 2, 6, 40)
  | "ascii" -> (String.make 8192 'a', 0, 4090, 4090)
  | "unicode" ->
      (String.concat "" (List.init 1024 (fun _ -> "aλ😀")), 0, 2048, 3584)
  | "edge" -> ("😀x", 0, 2, 4)
  | _ -> invalid_arg "near, ascii, unicode, or edge"

let () =
  let name = Sys.argv.(1) in
  let iter = int_of_string Sys.argv.(2) in
  let text, line, character, expected = fixture name in
  let max_bytes = if name = "edge" then 4 else 4096 in
  let source = Source.of_string text in
  let resolve () =
    Index.byte_offset_prefix source ~max_bytes ~line ~character
  in
  if resolve () <> Some expected then failwith "unexpected byte offset";
  for _ = 1 to 1000 do
    ignore (Sys.opaque_identity (resolve ()))
  done;
  Gc.full_major ();
  let bytes = Gc.allocated_bytes () in
  let start = Sys.time () in
  let checksum = ref 0 in
  for _ = 1 to iter do
    match Sys.opaque_identity (resolve ()) with
    | Some offset -> checksum := !checksum + offset
    | None -> failwith "prefix budget exhausted"
  done;
  let elapsed = (Sys.time () -. start) *. 1e9 in
  let allocated = Gc.allocated_bytes () -. bytes in
  if !checksum <> iter * expected then failwith "offset changed";
  Printf.printf "%s,%d,%.0f,%.0f,%d\n" name iter elapsed allocated !checksum
```
