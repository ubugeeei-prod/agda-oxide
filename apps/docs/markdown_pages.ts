// The page sources, built from the Markdown files in content/ by
// ag2o-docs_site (lib/agda/docs_site), an Agda program compiled to
// generated/docs_site.mjs. The build writes each page's source to
// `<path>index.html`, where layout.ts expects it.

import { mkdirSync, readdirSync, readFileSync, statSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { Worker } from "node:worker_threads";

/** A file of a site: its path relative to the site's root and its text. */
export type SiteFile = readonly [path: string, contents: string];

/** Build the page sources from the Markdown below `content` and write them
    below `root`. Returns the written paths, relative to `root`. */
export async function writePages(content: string, root: string) {
  const pages = (await buildSite(readSources(content))).filter(([path]) => path.endsWith(".html"));
  for (const [path, contents] of pages) {
    if (!safePath(path)) throw new Error(`ag2o-docs_site built an unsafe path: ${path}`);
    const target = join(root, path);
    mkdirSync(dirname(target), { recursive: true });
    writeFileSync(target, contents);
  }
  return pages.map(([path]) => path);
}

/** The built files for the source files. The generator recurses once per
    character, so it runs in a worker with a large stack. */
export function buildSite(sources: readonly SiteFile[]) {
  const generator = new URL("./generated/docs_site.mjs", import.meta.url).href;
  const worker = new Worker(
    `const { parentPort, workerData } = require("node:worker_threads");
import(workerData.generator).then(({ build_encoded }) =>
  parentPort.postMessage(build_encoded(workerData.input)));`,
    {
      eval: true,
      workerData: { generator, input: encodeFiles(sources) },
      resourceLimits: { stackSizeMb: 256 },
    },
  );
  return new Promise<SiteFile[]>((resolve, reject) => {
    worker.once("message", (output: string) => {
      void worker.terminate();
      const files = decodeFiles(output);
      if (files === undefined) reject(new Error("ag2o-docs_site returned a malformed file map"));
      else resolve(files);
    });
    worker.once("error", reject);
    worker.once("exit", (code) => reject(new Error(`ag2o-docs_site exited with ${code}`)));
  });
}

/** The files below `root`, in the order of their paths. */
export function readSources(root: string, relative = ""): SiteFile[] {
  return readdirSync(join(root, relative))
    .sort()
    .flatMap((name) => {
      const path = relative ? `${relative}/${name}` : name;
      return statSync(join(root, path)).isDirectory()
        ? readSources(root, path)
        : [[path, readFileSync(join(root, path), "utf8")] as const];
    });
}

/** A built path is relative and stays below the output directory. */
export function safePath(path: string) {
  return path !== "" && !path.startsWith("/") && !path.split("/").includes("..");
}

// The stream format of markdown.file_map: each path and each contents ends
// with NUL, and backslash and NUL are escaped as `\\` and `\0`.

const escapeField = (text: string) => text.replaceAll("\\", "\\\\").replaceAll("\0", "\\0");

/** The stream of the files. */
export function encodeFiles(files: readonly SiteFile[]) {
  return files
    .map(([path, contents]) => `${escapeField(path)}\0${escapeField(contents)}\0`)
    .join("");
}

/** The files of a stream, or undefined when the stream is malformed. */
export function decodeFiles(stream: string): SiteFile[] | undefined {
  const fields: string[] = [];
  let field = "";
  for (let index = 0; index < stream.length; index++) {
    const char = stream[index];
    if (char === "\0") {
      fields.push(field);
      field = "";
    } else if (char !== "\\") {
      field += char;
    } else {
      const escaped = stream[++index];
      if (escaped === "\\") field += "\\";
      else if (escaped === "0") field += "\0";
      else return undefined;
    }
  }
  if (field !== "" || fields.length % 2 !== 0) return undefined;
  const files: SiteFile[] = [];
  for (let index = 0; index < fields.length; index += 2)
    files.push([fields[index], fields[index + 1]]);
  return files;
}
