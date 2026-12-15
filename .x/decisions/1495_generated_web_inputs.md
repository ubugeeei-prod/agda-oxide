# Build the browser inputs from their Agda sources

The documentation generator, editor core, and demos are already reproducible
with the pinned Ag2O compiler. Website builds need the OxCaml toolchain for
the playground worker, so the same Dune invocation can build these inputs.
The source checkout carries the Agda modules and handwritten hosts.

`dune build @web/generated` promotes JavaScript, declarations, and the demo
Wasm binary into their existing import locations. The `until-clean` mode
lets `dune clean` remove those files. The native test aliases still exercise
the generation rules, and the browser tests exercise the resulting modules,
including the JavaScript and WebAssembly demo comparison. [Dune rule modes](https://dune.readthedocs.io/en/stable/reference/dune/rule.html#modes)

Starting without the three `generated/` directories, the Website Dune
command rebuilt all 17 files with blob hashes identical to the old committed
copies. The frozen install, checks, and unit tests run on those outputs.
