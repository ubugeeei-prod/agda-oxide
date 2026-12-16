// Assembles the built extension after `vp build`:
//   dist/extension/          the unpacked extension, ready to copy into
//                            ~/.vscode/extensions/<publisher>.<name>-<version>/
//   dist/agda-oxide.vsix     the same files as a VS Code package, for
//                            `code --install-extension`
// Both are reproducible: the same sources give the same bytes.

import {
  cpSync,
  existsSync,
  mkdirSync,
  readdirSync,
  readFileSync,
  rmSync,
  statSync,
  writeFileSync,
} from "node:fs";
import { dirname, join, relative } from "node:path";
import { fileURLToPath } from "node:url";
import {
  contentTypes,
  installedName,
  runtimeManifest,
  vsixManifest,
  type Manifest,
} from "./vsix.ts";
import { zip } from "./zip.ts";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const dist = join(root, "dist");
const unpacked = join(dist, "extension");

/** The files the extension needs at run time, relative to the package root. */
const shipped = [
  "dist/out/extension.cjs",
  "dist/out/infoview.js",
  "media",
  "syntaxes",
  "snippets",
  "language_configuration.json",
  "README.md",
];

function files(directory: string): string[] {
  return readdirSync(directory)
    .sort()
    .flatMap((name) => {
      const path = join(directory, name);
      return statSync(path).isDirectory() ? files(path) : [path];
    });
}

// A chunk shared between entries would be left behind; refuse it.
const built = readdirSync(join(root, "dist", "out")).filter((name) => !name.endsWith(".map"));
const expected = shipped
  .filter((path) => path.startsWith("dist/out/"))
  .map((path) => path.slice("dist/out/".length));
if (built.sort().join() !== expected.sort().join()) {
  throw new Error(`dist/out holds ${built.join(", ")}; expected only ${expected.join(", ")}`);
}

const manifest = JSON.parse(readFileSync(join(root, "package.json"), "utf8")) as Manifest;
for (const path of shipped) {
  if (!existsSync(join(root, path))) throw new Error(`missing ${path}; run vp build first`);
}

rmSync(unpacked, { recursive: true, force: true });
mkdirSync(unpacked, { recursive: true });
for (const path of shipped) {
  const target = path.startsWith("dist/") ? path.slice("dist/".length) : path;
  cpSync(join(root, path), join(unpacked, target), { recursive: true });
}
cpSync(join(root, "../../../LICENSE"), join(unpacked, "LICENSE.txt"));
writeFileSync(
  join(unpacked, "package.json"),
  `${JSON.stringify(runtimeManifest(manifest), null, 2)}\n`,
);

const entries = files(unpacked).map((path) => ({
  name: `extension/${relative(unpacked, path).split("\\").join("/")}`,
  data: readFileSync(path),
}));
entries.push(
  { name: "extension.vsixmanifest", data: Buffer.from(vsixManifest(manifest)) },
  {
    name: "[Content_Types].xml",
    data: Buffer.from(contentTypes(entries.map((entry) => entry.name))),
  },
);
const vsix = join(dist, "agda-oxide.vsix");
writeFileSync(vsix, zip(entries));
console.log(`${relative(root, unpacked)}/ installs as ${installedName(manifest)}`);
console.log(`${relative(root, vsix)} (${statSync(vsix).size} bytes)`);
