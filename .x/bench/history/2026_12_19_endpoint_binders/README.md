# Cubical endpoint binders

The 77 recorded Cubical Mini paths produced identical results on
release builds A (182f940d6) and B (the [binder change](../../../decisions/2583_endpoint_binders.md)).
The [alternating controls](controls.tsv) used Foundations/HLevel/Base.agda,
the pinned src root, reference mode, one job, compact diagnostics and
default limits. All eight processes checked 60 definitions.

Mean user CPU time rose from 0.155 to 0.160 seconds. These readings
have 0.01 second resolution and other checks were running. Peak
resident size was 39,239,680 and 39,157,760 bytes respectively.
