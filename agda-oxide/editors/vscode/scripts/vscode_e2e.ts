// Runs src/e2e/suite.ts inside a downloaded VS Code with the packaged
// extension (dist/extension/) against a real `ag2o lsp`:
//
//   AG2O=/path/to/ag2o node scripts/vscode_e2e.ts
//
// VSCODE_VERSION picks the VS Code build, by default the oldest the
// manifest's `engines.vscode` admits. On Linux without a display, run it
// under `xvfb-run -a`.

import { mkdirSync, mkdtempSync, readFileSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { runTests } from "@vscode/test-electron";

const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const server = process.env.AG2O;
if (server === undefined || server === "") throw new Error("set AG2O to the ag2o executable");

const manifest = JSON.parse(readFileSync(join(root, "package.json"), "utf8")) as {
  engines: { vscode: string };
};
const oldest = manifest.engines.vscode.replace(/^\^/, "");
const version = process.env.VSCODE_VERSION ?? oldest;

const workspace = mkdtempSync(join(tmpdir(), "ag2o-vscode-e2e-"));
mkdirSync(join(workspace, ".vscode"));
writeFileSync(
  join(workspace, ".vscode", "settings.json"),
  JSON.stringify({ "ag2o.server.path": server, "ag2o.trace.server": "messages" }, null, 2),
);
writeFileSync(
  join(workspace, "Demo.agda"),
  `module Demo where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

plus : Nat → Nat → Nat
plus m n = {! m !}

double : Nat → Nat
double n = ?
`,
);

// A file the suite never opens: its goal reaches the tree from the disk scan.
writeFileSync(
  join(workspace, "Other.agda"),
  "module Other where\n\npostulate A : Set\n\na : A\na = {! !}\n",
);

await runTests({
  version,
  extensionDevelopmentPath: join(root, "dist", "extension"),
  extensionTestsPath: join(root, "dist", "e2e", "e2e.cjs"),
  // VS Code, its profile and its extensions stay under dist/, which the
  // workspace audits and Dune skip.
  cachePath: join(root, "dist", "vscode_test"),
  launchArgs: [
    workspace,
    "--disable-extensions",
    "--disable-workspace-trust",
    "--skip-welcome",
    `--user-data-dir=${join(root, "dist", "vscode_test", "user")}`,
    `--extensions-dir=${join(root, "dist", "vscode_test", "extensions")}`,
  ],
});
