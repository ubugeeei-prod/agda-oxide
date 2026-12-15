# Reporting UTF-8 offsets during JSON rendering

Compare `19627c030` with [the revised renderer](../../../decisions/1558_json_render_offsets.md)
on Apple M5 Pro, macOS arm64, pinned OxCaml 5.4.0-ox9.
Use the [quoted-string probe](../2026_12_12_json_escaping/measure.patch)
and its [build procedure](../2026_12_12_json_escaping/README.md#method).
Pass the ASCII prefix length `i` to both calls to `check`. When both
renders raise `Error`, require the same `invalid UTF-8 string` message,
baseline offset zero and revised offset `i`. Keep every other equality
check. Each inserted byte precedes a valid four-byte lead, so any
malformed sequence starts at the inserted byte.

All 10,000 seeded strings and 16 timed inputs rendered identically.
All pairs allocated the same number of bytes. Each call returns an owned
string from a previously parsed value. A full major collection precedes
each batch. Alternate order and discard two warm-up pairs.

The table gives the median of 11 paired percentage changes in process
CPU time per render. Positive changes mean slower rendering. The
[first run](samples.csv) includes all controls. [Repeat](repeat.csv)
the four protocol cases, source and escapes with the two codec modules
linked in reverse order. Wall times varied widely on the shared host.

| Payload | First | Repeat |
| --- | ---: | ---: |
| Document change | +0.41% | −4.88% |
| 1,000 diagnostics | +0.49% | +0.06% |
| Hover | −0.28% | −4.82% |
| 1,000 completions | +1.54% | −5.74% |
| Source | −0.97% | −0.92% |
| Escapes | +1.11% | −1.67% |

The runs do not establish a consistent speed change. Transport and
end-to-end request latency were outside the measurement.
