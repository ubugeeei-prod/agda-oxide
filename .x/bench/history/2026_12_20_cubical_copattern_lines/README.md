# Preserve the declared endpoints of inferred record paths

On 91cace935 the [path assignment change](../../../decisions/2828_copattern_lines.md) checks the seven
definitions of the focused example with ordinary and lossy
unification. Both negative cases fail under both settings.
Agda 2.8.0 with `--no-default-libraries -i .` and all four evaluation
modes agree. The copattern, elaboration, expression, head order
and unification suites and lint audit passed.

On Cubical f92da774, CupProductTensor advances from a type error
at 236 to the default resource limit (29.57 s user time and
2,109,997,056 bytes peak RSS). No module is counted.

The [control](controls.tsv) used fresh release processes on the Apple
M5 Pro with the pinned compiler. The builds shared the host with other
checks. All runs checked 163 definitions. Mean user time was 2.500 s
on 91cace935 (A) and 2.443 s with the change (B). Peak RSS rose from
319,619,072 to 320,159,744 bytes.

    ag2o check --jobs 1 --eval-mode reference --diagnostics compact --include . Cubical/HITs/Truncation/Properties.agda
