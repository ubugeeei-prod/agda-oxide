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

/** The built files for the source files. */
export async function buildSite(sources: readonly SiteFile[]) {
  const files = groups(decodeFields(await generate("build_encoded", encodeFiles(sources))), 2);
  if (files === undefined) throw new Error("ag2o-docs_site returned a malformed file map");
  return files.map(([path, contents]) => [path, contents] as const);
}

/** An entry of a Markdown catalogue; see `docs_site.catalogue`. An empty
    destination marks an item that is not a link and a description. */
export type CatalogueEntry = {
  section: string;
  topic: string;
  destination: string;
  title: string;
  description: string;
};

/** The entries of a Markdown catalogue, in document order. */
export async function readCatalogue(markdown: string): Promise<CatalogueEntry[]> {
  const entries = groups(decodeFields(await generate("catalogue_stream", markdown)), 5);
  if (entries === undefined) throw new Error("ag2o-docs_site returned a malformed catalogue");
  return entries.map(([section, topic, destination, title, description]) => ({
    section,
    topic,
    destination,
    title,
    description,
  }));
}

/** Run an export of generated/docs_site.mjs. The generator recurses once
    per character, so it runs in a worker with a large stack. */
function generate(name: "build_encoded" | "catalogue_stream", input: string) {
  const generator = new URL("./generated/docs_site.mjs", import.meta.url).href;
  const worker = new Worker(
    `const { parentPort, workerData } = require("node:worker_threads");
import(workerData.generator).then((generator) =>
  parentPort.postMessage(generator[workerData.name](workerData.input)));`,
    {
      eval: true,
      workerData: { generator, name, input },
      resourceLimits: { stackSizeMb: 256 },
    },
  );
  return new Promise<string>((resolve, reject) => {
    worker.once("message", (output: string) => {
      void worker.terminate();
      resolve(output);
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
  return groups(decodeFields(stream), 2)?.map(([path, contents]) => [path, contents] as const);
}

/** The fields of a stream, or undefined when the stream is malformed. */
export function decodeFields(stream: string): string[] | undefined {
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
  return field === "" ? fields : undefined;
}

/** The fields in groups of `size`, or undefined when they do not divide. */
function groups(fields: string[] | undefined, size: number) {
  if (fields === undefined || fields.length % size !== 0) return undefined;
  const groups: string[][] = [];
  for (let index = 0; index < fields.length; index += size)
    groups.push(fields.slice(index, index + size));
  return groups;
}
