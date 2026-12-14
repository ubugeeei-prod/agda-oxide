# Prove the JSON-RPC header budgets

[`json_rpc.mli`](../../lib/json_rpc/json_rpc.mli) documents that
`read_length` reads only the header, bounded to 8 KiB and 32 fields, and
returns `None` only at a clean frame boundary.
[`json_rpc.agda`](../../lib/json_rpc/json_rpc.agda) proved the framing at
the token level and the digit reading of the length, not the header loop.

`Headers limit` follows `header_line` and the field loop of
[`json_rpc.ml`](../../lib/json_rpc/json_rpc.ml) over byte codes:

* `collect`, `read-byte`, `after-cr`, `lf`: each byte is charged against
  the shared counter before it is read, including both bytes of CRLF. A
  bare CR, a bare LF, and any byte other than TAB and 32 .. 126 are
  refused.
* `headers`, `finish`, `another`, `on-field`: an empty line ends the header,
  and a frame needs a Content-Length. The 33rd field and duplicate
  Content-Length or Content-Type fields are refused. The parsing of one
  field is a parameter.
* `collect-within`, `headers-within`, `read-length-within`: every outcome,
  frame, clean end or error, has consumed at most `header_limit` bytes,
  whatever the input.
* `clean-before-any`, `truncated-after`: an end of input is a clean
  boundary before the first byte and a truncated header after any.
* `one-field`, `over-budget`, `no-frame`: a five-byte header within 8 KiB
  and past a 4-byte budget, and a clean end, by evaluation.

Agda 2.8.0 checks the file with `--safe --without-K --double-check`. ag2o
checks it in all four evaluation modes (211 definitions). ag2o rejected a
mutation that drops the budget check. A new case in `json_rpc_test.ml`
admits 32 fields and refuses the 33rd. The existing cases cover the byte
budget at 8192 and 8193 bytes.
