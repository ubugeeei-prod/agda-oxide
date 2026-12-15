# 1694. Organize pragma tests by options and builtin responsibilities

Keep the `pragmas_test.exe` runner and its two suites. The builtin
groups cover binding, primitive equations, datatype roles, conversion
signatures, and reflection. The paired test basenames match the
responsibilities of the elaborator components. Other groups cover
inference modes, checking options, guardedness and warnings, and
floating-point conversion. The existing builtin source snippets have
a shared test module.

The original 2,654-line file now has a 13-line runner and companions
of at most 558 lines. The existing 90 cases and the differential
test against Agda 2.8.0 verdicts for 3,000 inputs produce identical
ordered progress logs. The pinned build, `@fmt`, and `@lint` pass.
