# Separate CLI requests, source checks and command execution

Keep each handwritten file within 666 physical lines. Two private modules
now share the existing CLI library. `Cli_request` parses arguments and
`Cli_check` owns the per-source budget, import resolution, diagnostics
and ordered file processing. Keep the serial loop beside the checker
based on the [batch measurements](../bench/history/2026_12_15_cli_split/README.md).
The public interface, `Cli_io` effects and `agx.ml` process boundary stay
unchanged.

Keep all five integration sections, their Dune dependencies and their
registration order. Split the cases by command, recursion, data, ABI,
tooling and protocol, sharing process and linked-object helpers. At
`3790a7088` the five progress logs matched byte for byte for all 97 cases.
All ten existing CLI unit cases passed and an additional case rejects
invalid requests before reading input. The production I/O audit passed.

The new safe specifications cover positive job counts and keeping
standard input on the calling domain. Agda 2.8.0 double-checked both.
Ag2O checked them in reference, cached, native and projection modes.
The tests exercise the parser and worker selection on real requests.
