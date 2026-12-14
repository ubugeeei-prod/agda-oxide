# Return Booleans from unary entries

[Decision 1317](1317_boolean_words.md) carried Booleans as words inside
natural functions and planned the entry and output for `Nat → Bool`.
Admit that entry in both backends.

The [unary compiler](../../agda-oxide/semantics/jit/runtime/nat_jit.ml) accepts an
explicit `Nat → Nat` or `Nat → Bool` entry and reports which through
`Nat_jit.kind`. The lowering is unchanged: a Boolean result is the word
0 or 1. The command line keeps production I/O at the root:

- `ag2o run --nat` prints `false` or `true` on each line for a Boolean
  entry. The batch is published only after every input succeeds.
- `ag2o build --nat -o` links a driver that prints the same literals.
  It shares its input parser, limits and exit statuses with the natural
  driver, which only formats results differently.
- `ag2o build object --nat` keeps `int64_t agx_entry_nat(int64_t)`. It
  returns 1 for `true`, 0 for `false`, −1 for an invalid input or an
  overflow and −2 when the step budget runs out.

Natural entries keep byte-identical output. Their driver source is
generated from the same template with the original formatting call.
Other result types remain refused with "expected an explicit Nat → Nat
or Nat → Bool entry".

## Evidence

[Backend tests](../../agda-oxide/semantics/jit/runtime/nat_jit_test.ml) check the reported
kind, the 0 and 1 words through the step limit and the refusal of another
data type. A [command test](../../agda-oxide/bin/agx_test.ml) compares
`ag2o run`, the linked driver and a C host, including exhaustion and an
invalid word. The existing natural command tests still compare exact
output. The [measurements](../bench/history/2026_12_14_boolean_entries/README.md)
show the Boolean object identical to a natural entry returning 1 or 0.
