# Generate the playground catalogue in Vite

The example index in `web/playground/examples/index.md` defines the menu's
labels and order. The playground and editor use the same Vite plugin to read
the index with the Agda catalogue reader and expose the labels as a virtual
module. The checkout no longer carries a generated copy of the TypeScript
table.

The unit test compares the virtual module's exports with the Markdown
reader's output. The plugin watches the index and updates the module in the
development server. The browser test runner reads the index directly in Node
and passes its labels to the same catalogue function. [Vite virtual modules](https://vite.dev/guide/api-plugin.html#virtual-modules-convention)
