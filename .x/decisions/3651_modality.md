# Check the Modality root in Equality

Count `Modality.agda` after its own Agda 2.8.0 check and four
release checks under the default limits. All four reported 948
definitions. This root adds one file alongside
[Very-modal](3650_very_modal.md).

The separate Empty-modal proof still has an unresolved implicit
argument at 449:77. Can level inference recover that argument when
the section is applied to a constructed bijection?

See the [replay and cumulative inventory](../bench/history/2026_12_23_modality/README.md).
