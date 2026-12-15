import { fileURLToPath } from "node:url";
import { brandApp } from "@ag2o/brand/site";
import { exampleLabelsPlugin } from "@ag2o/playground/example_index";
import { defineConfig } from "vite-plus";

// An editor whose core is the Agda library ag2o-editor, mounted at editor/
// beside the playground, and the page that hosts it or Monaco for
// .x/bench/editor. ag2o's output in generated/ stays byte-identical, because
// Dune compares it.
const root = fileURLToPath(new URL(".", import.meta.url));

export default defineConfig({
  ...brandApp("editor/"),
  root,
  plugins: [exampleLabelsPlugin()],
  build: {
    ...brandApp("editor/").build,
    rolldownOptions: { input: { index: `${root}index.html`, bench: `${root}bench.html` } },
  },
  fmt: { ignorePatterns: ["generated/**"] },
  lint: {
    ignorePatterns: ["generated/**"],
    options: { typeAware: true, typeCheck: true },
  },
});
