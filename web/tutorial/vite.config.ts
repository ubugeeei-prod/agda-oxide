import { join } from "node:path";
import { fileURLToPath } from "node:url";
import { colorAgdaBlocks, colorShellBlocks } from "@ag2o/brand/code_blocks";
import { brandApp, checkerWorker } from "@ag2o/brand/site";
import { defineConfig } from "vite-plus";
import { renderLessons } from "./lessons";

// The Japanese tutorial, mounted at tutorial/. Its editor and checker come
// from the playground; its lessons are Markdown in lessons/, built by the
// documentation's generator; its static code is coloured at build time.
const root = fileURLToPath(new URL(".", import.meta.url));
const lessons = join(root, "lessons");

export default defineConfig({
  ...brandApp("tutorial/"),
  root,
  test: { include: ["*_test.ts"] },
  lint: { options: { typeAware: true, typeCheck: true } },
  plugins: [
    {
      name: "ag2o-tutorial-lessons",
      transformIndexHtml: {
        order: "pre",
        handler: async (html) =>
          colorAgdaBlocks(colorShellBlocks(await renderLessons(html, lessons)), checkerWorker),
      },
      configureServer(server) {
        // Reload the page when a lesson's Markdown changes.
        server.watcher.add(lessons);
        server.watcher.on("all", (_, file) => {
          if (file.startsWith(lessons)) server.ws.send({ type: "full-reload" });
        });
      },
    },
  ],
});
