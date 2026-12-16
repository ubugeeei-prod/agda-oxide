// Drives a real `ag2o lsp` the way the extension does: initialize, open a
// document with goals, and use the ag2o/ protocol through the extension's
// own parsing, lookup and rendering. The server is $AG2O, else the Dune
// build's ag2o, else `ag2o` on PATH; the suite is skipped without one.
// Features the server does not advertise are checked to degrade instead.

import { spawnSync } from "node:child_process";
import { existsSync, mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { afterAll, beforeAll, describe, expect, it } from "vite-plus/test";
import { applyEdits, LspProcess } from "../scripts/lsp_harness";
import { makeTable, step } from "./abbreviations";
import { scannedGoals } from "./holes";
import { renderInfoview } from "./infoview_html";
import {
  clientExperimental,
  goalAt,
  parseFeatures,
  type Abbreviations,
  type DidCheck,
  type Features,
  type GoalsResult,
  type InfoviewResult,
} from "./protocol";

function findServer(): string | undefined {
  const configured = process.env.AG2O;
  if (configured !== undefined && configured !== "") return configured;
  const built = new URL("../../../../_build/default/agda-oxide/bin/ag2o.exe", import.meta.url);
  if (existsSync(built)) return built.pathname;
  const found = spawnSync("ag2o", ["--version"], { encoding: "utf8" });
  return found.status === 0 ? "ag2o" : undefined;
}

const server = findServer();
// With AG2O_STRICT=1 a protocol feature the server does not advertise fails
// its case instead of passing as degraded.
const strict = process.env.AG2O_STRICT === "1";

function advertised(present: boolean, feature: string): boolean {
  if (!present && strict) throw new Error(`the server does not advertise ${feature}`);
  return present;
}

const source = `module Demo where

data Nat : Set where
  zero : Nat
  suc  : Nat → Nat

plus : Nat → Nat → Nat
plus m n = {! m !}

double : Nat → Nat
double n = ?
`;

describe.skipIf(server === undefined)("ag2o lsp integration", () => {
  let lsp: LspProcess;
  let features: Features;
  let text = source;
  let version = 1;
  const directory = mkdtempSync(join(tmpdir(), "ag2o-vscode-"));
  const file = join(directory, "Demo.agda");
  const uri = pathToFileURL(file).toString();

  beforeAll(async () => {
    writeFileSync(file, source);
    lsp = new LspProcess(server as string, ["lsp"], directory);
    lsp.handlers.set("workspace/applyEdit", (params) => {
      const edit = (
        params as {
          edit: { documentChanges?: { textDocument: { uri: string }; edits: never[] }[] };
        }
      ).edit;
      for (const change of edit.documentChanges ?? []) {
        if (change.textDocument.uri === uri) text = applyEdits(text, change.edits);
      }
      return { applied: true };
    });
    const result = await lsp.request<{ capabilities: unknown }>("initialize", {
      processId: process.pid,
      rootUri: pathToFileURL(directory).toString(),
      capabilities: {
        experimental: clientExperimental,
        workspace: { applyEdit: true, workspaceEdit: { documentChanges: true } },
        textDocument: {
          hover: { contentFormat: ["markdown", "plaintext"] },
          publishDiagnostics: { versionSupport: true },
        },
      },
    });
    features = parseFeatures(result.capabilities);
    lsp.notify("initialized", {});
    lsp.notify("textDocument/didOpen", {
      textDocument: { uri, languageId: "agda", version, text },
    });
    await lsp.waitFor<{ uri: string }>(
      "textDocument/publishDiagnostics",
      (params) => params.uri === uri,
    );
  }, 60_000);

  afterAll(async () => {
    expect(await lsp.close()).toBe(0);
  }, 20_000);

  it("should report exactly the unsolved goals the lexical scan finds", () => {
    const published = lsp.notifications.filter(
      (entry) =>
        entry.method === "textDocument/publishDiagnostics" &&
        (entry.params as { uri: string }).uri === uri,
    );
    const last = published.at(-1)?.params as {
      diagnostics: { severity?: number; range: unknown }[];
    };
    const errors = last.diagnostics.filter((diagnostic) => diagnostic.severity === 1);
    // ag2o check fails on every unresolved goal, at the goal's range.
    expect(errors.map((diagnostic) => diagnostic.range)).toEqual(
      scannedGoals(source).map((goal) => goal.range),
    );
  });

  it("should answer hover like any LSP server", async () => {
    const hover = await lsp.request<{ contents: unknown } | null>("textDocument/hover", {
      textDocument: { uri },
      position: { line: 6, character: 1 },
    });
    expect(hover).not.toBeNull();
  });

  it("should list the goals the lexical scan finds", async () => {
    const scanned = scannedGoals(text);
    expect(scanned.map((goal) => goal.contents)).toEqual(["m", undefined]);
    if (!advertised(features.infoview, "infoview")) return;
    await lsp.waitFor<DidCheck>(
      "ag2o/didCheck",
      (params) => params.uri === uri && params.version === version,
    );
    const reply = await lsp.request<GoalsResult>("ag2o/goals", { textDocument: { uri } });
    expect(reply.version).toBe(version);
    expect(reply.goals.map((goal) => goal.range)).toEqual(scanned.map((goal) => goal.range));
    expect(reply.goals[1].type.text).toBe("Nat");
  });

  it("should show the goal at the cursor in the infoview", async () => {
    if (!advertised(features.infoview, "infoview")) return;
    const position = { line: 10, character: 11 };
    const reply = await lsp.request<InfoviewResult>("ag2o/infoview", {
      textDocument: { uri },
      position,
    });
    const goals = (await lsp.request<GoalsResult>("ag2o/goals", { textDocument: { uri } })).goals;
    expect(reply.goal?.id).toBe(goalAt(goals, position)?.id);
    expect(reply.goal?.context.map((entry) => entry.name)).toContain("n");
    const { html } = renderInfoview({
      connected: true,
      status: "ready",
      goal: reply.goal,
      diagnostics: reply.diagnostics,
      messages: reply.messages,
      goals,
      pins: [],
      history: [],
      actions: features.commands,
    });
    expect(html).toContain(`<span class="hyp-name">n</span>`);
  });

  it("should serve the abbreviations the bundled copy holds", async () => {
    if (!advertised(features.flags.has("abbreviations"), "abbreviations")) return;
    const reply = await lsp.request<Abbreviations>("ag2o/abbreviations", {});
    const table = makeTable(reply.leader, reply.abbreviations, reply.candidates);
    expect(step(table, "bN")).toEqual({ kind: "replace", symbol: "ℕ" });
  });

  it("should give an expression to a goal through applyEdit", async () => {
    if (!advertised(features.commands.has("ag2o.give"), "ag2o.give")) return;
    const goals = (await lsp.request<GoalsResult>("ag2o/goals", { textDocument: { uri } })).goals;
    const result = await lsp.request<{ applied: boolean }>("workspace/executeCommand", {
      command: "ag2o.give",
      arguments: [{ uri, version, goal: goals[1].id, expression: "suc n" }],
    });
    expect(result).toEqual({ applied: true });
    expect(text).toContain("double n = suc n");
    version++;
    lsp.notify("textDocument/didChange", {
      textDocument: { uri, version },
      contentChanges: [{ text }],
    });
    const after = await lsp.waitFor<DidCheck>(
      "ag2o/didCheck",
      (params) => params.uri === uri && params.version === version,
    );
    expect(after.goalCount).toBe(1);
  });

  it("should reject a command for a stale version", async () => {
    if (!advertised(features.commands.has("ag2o.goalTypeAndContext"), "ag2o.goalTypeAndContext"))
      return;
    await expect(
      lsp.request("workspace/executeCommand", {
        command: "ag2o.goalTypeAndContext",
        arguments: [{ uri, version: version + 100, goal: "0" }],
      }),
    ).rejects.toMatchObject({ code: -32602 });
  });
});
