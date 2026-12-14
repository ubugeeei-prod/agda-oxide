import { fileURLToPath } from "node:url";
import { colorAgdaBlocks, colorShellBlocks } from "@ag2o/brand/code_blocks";
import { brandApp, checkerWorker } from "@ag2o/brand/site";
import { defineConfig } from "vite-plus";

// The Japanese tutorial, mounted at tutorial/. Its editor and checker come
// from the playground; its static code is coloured at build time.
export default defineConfig({
  ...brandApp("tutorial/"),
  root: fileURLToPath(new URL(".", import.meta.url)),
  lint: { options: { typeAware: true, typeCheck: true } },
  plugins: [
    {
      name: "ag2o-code-blocks",
      transformIndexHtml: {
        order: "pre",
        handler: (html) => colorAgdaBlocks(colorShellBlocks(html), checkerWorker),
      },
    },
  ],
});
