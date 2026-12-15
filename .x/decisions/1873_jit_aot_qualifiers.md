# Use short module names inside JIT and AOT

Keep module aliases beside the code that uses them. For example, the
erased natural compiler uses Plan for the plan representation and State
for its own lowering state. The AOT tests call RuntimeJit explicitly
where they compare two backends. Name the Term state or closure type
once at a function boundary when several fields need disambiguation.

Keep the installed signatures, external library names, standard library
I/O paths and the emitted evaluator's public module references. Leave
single test registrations qualified by the actual test module.

Compare against `666622c2a` with pinned OxCaml 5.4.0-ox9 on macOS arm64.
All 349 JIT and AOT tests passed before and after, including execution of
emitted code, budget checks and object snapshots. The sorted logs and
generated emitted_test.ml matched byte for byte. Import and line audits
passed.

Compare the native object code with `otool -s __TEXT __text`. Of 30
production objects, 29 had identical instruction sections. In
nat_erased_loop.o the same 6,885 instruction words occupied 27,540 bytes.
The only differences were a rotation of the region from 0x1d38 to
0x1ef8 at 0x1de8 and a swap of two 64-byte regions at 0x4d80 and
0x4ea0. Reordering those bytes reproduced the new section exactly.
This comparison covers the code sections before linking.
