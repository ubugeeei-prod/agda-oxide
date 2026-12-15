# Keep historical measurements linked to their source

The [kernel](1851_core_source_directories.md) and
[elaboration](1874_elaboration_source_areas.md) directory moves changed
the source paths used by decision records and benchmark reports.
Update their relative Markdown link destinations while preserving the
original link text, commands, plain paths, code examples and samples.

Use the file moves for links to whole files. For the 13 links to
specific lines, locate the operation described by the record in the
current implementation. For example, ordinary recursive quotation
and the exported sharing implementation now live in separate modules.

At `7ca405bf9` the two directories contained 631 links to kernel or
elaboration files. The update changes 192 kernel links and 437 elaboration
links across 418 Markdown files. The two links to the elaboration guide
remain valid. Resolve each destination relative to the referring document
and check its tracked file and any line number. Comparing the documents
with just these destinations masked preserved all other bytes.
