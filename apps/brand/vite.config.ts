import { defineConfig } from "vite-plus";

// The brand is a library of the other apps: it has tests but no pages. The
// design handoff in public/design/ stays byte-identical to the owner's files.
export default defineConfig({
  test: { include: ["src/**/*_test.ts"] },
  fmt: { ignorePatterns: ["public/design/**"] },
  lint: { options: { typeAware: true, typeCheck: true } },
});
