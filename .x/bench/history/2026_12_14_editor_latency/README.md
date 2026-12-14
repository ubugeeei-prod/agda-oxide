# Editor keystroke-to-diagnostics latency

[Language server](../../../../agda-oxide/lsp/README.md) · [Error recovery](../../../decisions/1349_editor_error_recovery.md)

The time from a `textDocument/didChange` to the published diagnostics of
`agda-oxide/semantics/core/unify.agda` (3,699 lines, 142 KB, 1,071
definitions, no errors), before any incremental recheck exists. Each change
adds or removes a trailing space on one line, so every revision checks: line 9
for an edit near the start, the fourth line from the end for one near the
end. Five changes per run; the median, minimum, and maximum are shown.

The native measurement drives `Lsp.receive` in one process (release OxCaml
5.4.0+ox, arm64 macOS, shared load). The Wasm measurement loads the
playground's `agx_worker.bc.wasm.js` into Node.js 26 and sends the same
messages, as the browser worker does. Both include checking with error
recovery, linting, and the position index.

| Path | Edit | Open | Change median | Min | Max |
| --- | --- | ---: | ---: | ---: | ---: |
| native | near the start | 59 ms | 55 ms | 53 ms | 62 ms |
| native | near the end | 55 ms | 91 ms | 66 ms | 109 ms |
| Wasm | near the start | 306 ms | 173 ms | 157 ms | 205 ms |
| Wasm | near the end | 297 ms | 189 ms | 173 ms | 218 ms |

Every keystroke rechecks the whole module from its imports. The largest
Agda file in the repository, `eval.agda` at 167 KB, is of the same order.
This is the baseline for incremental rechecks that reuse a checked prefix.
