# Include the Iowa library's Huffman source directory

The pinned [Huffman Makefile](https://github.com/cedille/ial/blob/f3f0261904577e930bd7646934f756679a6cbba6/huffman/Makefile)
uses the local directory and the library root as include paths. Its
modules declare unqualified names. Add the nested source directory
to the IAL fixture alone. Keep the package root, all 91 inputs, the
pinned revision and flags unchanged. Do not fetch or generate the
external parser dependency.

The corpus collector with explicit roots and library discovery disabled
checks 79 files and rejects 12. The previous 78 all pass. The only new
success is huffman-tree.agda, with 16 definitions. Agda 2.8.0 double
checked all 79 paths on a tracked source export. The four Ag2O evaluator
modes produced byte-identical compact output.

Four other Huffman files lack parse or parse-tree. Adding cruft to the
search path would make the module int ambiguous under Agda 2.8.0.
Keep both files under cruft out of the accepted set.
