# Name the integer option and Unicode table modules at their call sites

Use IntOption for the reusable integer option library in the dependency
reader. The same name covers both optional entries and present query
identities. Use Tables for private Unicode page and case mappings. Both
implementation aliases stay behind the existing interfaces. Keep the
installed module names and diagnostic strings unchanged.

With OxCaml 5.4.0-ox9 on macOS arm64, the before and after traces matched
for all 25 incremental and Unicode cases. The pinned Unicode digest covers
all 1,114,112 code points. Each of the cached and tracked query loops used
80 bytes over 100,000 reads with checksum 4,200,000 on both builds. The
three integer option tests passed as well.

Compare the two native implementation objects with `666622c2a` as
included in `c1b8a90f2`. The `otool -s __TEXT __text` dumps matched byte
for byte. All three incremental and Unicode specifications passed upstream
Agda with safe double checking.
