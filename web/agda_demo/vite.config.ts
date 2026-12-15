import { fileURLToPath } from "node:url";
import { defineConfig } from "vite-plus";

// Counters and a search box written in Agda and compiled by ag2o build
// --target js, mounted at agda_demo/. ag2o's output in generated/ stays
// byte-identical, because Dune compares it.
export default defineConfig({
  base: "./",
  root: fileURLToPath(new URL(".", import.meta.url)),
  publicDir: false,
  fmt: { ignorePatterns: ["generated/**"] },
  lint: {
    ignorePatterns: ["generated/**"],
    options: { typeAware: true, typeCheck: true },
  },
});
