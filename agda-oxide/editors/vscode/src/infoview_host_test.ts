import { describe, expect, it } from "vite-plus/test";
import {
  infoviewPage,
  notification,
  relayFailure,
  result,
  routeViewMessage,
  themeKind,
} from "./infoview_host";

const commands = new Set(["ag2o.give", "ag2o.inferType"]);
const range = { start: { line: 1, character: 2 }, end: { line: 1, character: 5 } };

describe("infoview host routing", () => {
  it("should answer connect itself", () => {
    expect(
      routeViewMessage(
        { jsonrpc: "2.0", id: 1, method: "infoview/connect", params: { client: "x" } },
        commands,
      ),
    ).toEqual({
      kind: "connect",
      id: 1,
    });
  });

  it("should reveal a well-formed range", () => {
    const message = {
      jsonrpc: "2.0",
      id: "r",
      method: "infoview/reveal",
      params: { uri: "file:///A.agda", range, takeFocus: true },
    };
    expect(routeViewMessage(message, commands)).toEqual({
      kind: "reveal",
      id: "r",
      uri: "file:///A.agda",
      range,
      takeFocus: true,
    });
  });

  it("should reject a malformed reveal", () => {
    const bad = { start: { line: -1, character: 0 }, end: { line: 0, character: 0 } };
    expect(
      routeViewMessage(
        { jsonrpc: "2.0", id: 2, method: "infoview/reveal", params: { uri: "x", range: bad } },
        commands,
      ),
    ).toMatchObject({ kind: "reject", id: 2, code: -32602 });
  });

  it("should relay ag2o requests unchanged", () => {
    const params = { textDocument: { uri: "file:///A.agda" }, position: range.start };
    expect(
      routeViewMessage({ jsonrpc: "2.0", id: 3, method: "ag2o/infoview", params }, commands),
    ).toEqual({
      kind: "forward",
      id: 3,
      method: "ag2o/infoview",
      params,
    });
  });

  it("should relay only the commands the server offers", () => {
    const give = { command: "ag2o.give", arguments: [{ uri: "u", version: 1, goal: "0" }] };
    expect(
      routeViewMessage(
        { jsonrpc: "2.0", id: 4, method: "workspace/executeCommand", params: give },
        commands,
      ),
    ).toEqual({
      kind: "forward",
      id: 4,
      method: "workspace/executeCommand",
      params: give,
    });
    const other = { command: "editor.action.deleteLines", arguments: [] };
    expect(
      routeViewMessage(
        { jsonrpc: "2.0", id: 5, method: "workspace/executeCommand", params: other },
        commands,
      ),
    ).toMatchObject({ kind: "reject", code: -32602 });
  });

  it("should refuse other LSP requests", () => {
    expect(
      routeViewMessage(
        { jsonrpc: "2.0", id: 6, method: "textDocument/rename", params: {} },
        commands,
      ),
    ).toMatchObject({ kind: "reject", code: -32601 });
  });

  it("should ignore notifications and non-JSON-RPC values", () => {
    expect(
      routeViewMessage({ jsonrpc: "2.0", method: "ag2o/goals", params: {} }, commands),
    ).toEqual({ kind: "ignore" });
    expect(routeViewMessage({ id: 1, method: "infoview/connect" }, commands)).toEqual({
      kind: "ignore",
    });
    expect(routeViewMessage("infoview/connect", commands)).toEqual({ kind: "ignore" });
  });
});

describe("infoview host messages", () => {
  it("should build replies and notifications", () => {
    expect(result(1, undefined)).toEqual({ jsonrpc: "2.0", id: 1, result: null });
    expect(notification("infoview/theme", { kind: "dark" })).toEqual({
      jsonrpc: "2.0",
      method: "infoview/theme",
      params: { kind: "dark" },
    });
  });

  it("should keep the server's error code when relaying a failure", () => {
    const error = Object.assign(new Error("stale document version"), { code: -32602 });
    expect(relayFailure(7, error)).toEqual({
      jsonrpc: "2.0",
      id: 7,
      error: { code: -32602, message: "stale document version" },
    });
    expect(relayFailure(8, "boom")).toMatchObject({ error: { code: -32603, message: "boom" } });
  });

  it("should map VS Code's theme kinds", () => {
    expect([1, 2, 3, 4].map(themeKind)).toEqual(["light", "dark", "highContrast", "highContrast"]);
  });
});

describe("infoview page", () => {
  it("should admit only the extension's resources", () => {
    const page = infoviewPage({
      cspSource: "vscode-resource:",
      scriptUri: "i.js",
      styleUri: "s.css",
    });
    expect(page).toContain(
      `content="default-src &#39;none&#39;; script-src vscode-resource:; style-src vscode-resource:; font-src vscode-resource:; img-src vscode-resource: data:; base-uri &#39;none&#39;; form-action &#39;none&#39;"`,
    );
    expect(page).toContain(`<script type="module" src="i.js"></script>`);
    expect(page).toContain(`<div id="ag2o-infoview"></div>`);
    expect(page).not.toMatch(/https?:|<script>/);
  });

  it("should escape resource URIs", () => {
    expect(infoviewPage({ cspSource: "x", scriptUri: `"><script>`, styleUri: "s" })).not.toContain(
      `"><script>`,
    );
  });
});
