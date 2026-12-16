// The VS Code side of the shared infoview's host protocol
// (agda-oxide/editors/infoview/README.md): which messages from the webview
// the extension answers itself, which it relays to the language server, and
// the page that loads the infoview's bundle. A webview is untrusted input,
// so the relay admits only the `ag2o/` requests and the protocol's commands.

import type { Range } from "./protocol";

export type JsonRpcId = number | string;

export type ViewMessage =
  | { kind: "connect"; id: JsonRpcId }
  | { kind: "reveal"; id: JsonRpcId; uri: string; range: Range; takeFocus: boolean }
  | { kind: "forward"; id: JsonRpcId; method: string; params: object }
  | { kind: "reject"; id: JsonRpcId; code: number; message: string }
  | { kind: "ignore" };

function isRecord(value: unknown): value is Record<string, unknown> {
  return typeof value === "object" && value !== null && !Array.isArray(value);
}

function isPosition(value: unknown): boolean {
  return (
    isRecord(value) &&
    Number.isSafeInteger(value.line) &&
    Number.isSafeInteger(value.character) &&
    (value.line as number) >= 0 &&
    (value.character as number) >= 0
  );
}

function isRange(value: unknown): value is Range {
  return isRecord(value) && isPosition(value.start) && isPosition(value.end);
}

/**
 * Sorts a message from the webview. `commands` are the protocol commands
 * the server advertised; others are refused before they reach it.
 */
export function routeViewMessage(message: unknown, commands: ReadonlySet<string>): ViewMessage {
  if (!isRecord(message) || message.jsonrpc !== "2.0" || typeof message.method !== "string") {
    return { kind: "ignore" };
  }
  const id = message.id;
  // Notifications from the view carry nothing the host needs.
  if (typeof id !== "number" && typeof id !== "string") return { kind: "ignore" };
  const method = message.method;
  const params = isRecord(message.params) ? message.params : undefined;
  const invalid = (text: string): ViewMessage => ({
    kind: "reject",
    id,
    code: -32602,
    message: text,
  });
  switch (method) {
    case "infoview/connect":
      return { kind: "connect", id };
    case "infoview/reveal":
      if (params === undefined || typeof params.uri !== "string" || !isRange(params.range)) {
        return invalid("infoview/reveal needs a uri and a range");
      }
      return {
        kind: "reveal",
        id,
        uri: params.uri,
        range: params.range,
        takeFocus: params.takeFocus === true,
      };
    case "workspace/executeCommand": {
      const command = params?.command;
      if (
        typeof command !== "string" ||
        !commands.has(command) ||
        !Array.isArray(params?.arguments)
      ) {
        return invalid("the server does not offer this command");
      }
      return { kind: "forward", id, method, params: { command, arguments: params.arguments } };
    }
    default:
      if (method.startsWith("ag2o/") && params !== undefined)
        return { kind: "forward", id, method, params };
      return {
        kind: "reject",
        id,
        code: -32601,
        message: `${method} is not available to the infoview`,
      };
  }
}

export function result(id: JsonRpcId, value: unknown): object {
  return { jsonrpc: "2.0", id, result: value ?? null };
}

export function failure(id: JsonRpcId, code: number, message: string): object {
  return { jsonrpc: "2.0", id, error: { code, message } };
}

export function notification(method: string, params: unknown): object {
  return { jsonrpc: "2.0", method, params };
}

/** The JSON-RPC error a failed relay reports to the view. */
export function relayFailure(id: JsonRpcId, error: unknown): object {
  const code =
    isRecord(error) && Number.isSafeInteger(error.code) ? (error.code as number) : -32603;
  const message = error instanceof Error ? error.message : String(error);
  return failure(id, code, message);
}

export type Theme = "light" | "dark" | "highContrast";

/** VS Code's `ColorThemeKind`: 1 light, 2 dark, 3 high contrast, 4 high contrast light. */
export function themeKind(kind: number): Theme {
  return kind === 2 ? "dark" : kind === 3 || kind === 4 ? "highContrast" : "light";
}

function escape(text: string): string {
  return text.replace(/[&<>"']/g, (character) => `&#${character.charCodeAt(0)};`);
}

/**
 * The webview document. It admits only the extension's copy of the
 * infoview's script and stylesheet: no inline code, no remote resources.
 */
export function infoviewPage(options: {
  cspSource: string;
  scriptUri: string;
  styleUri: string;
}): string {
  const source = options.cspSource;
  const policy = [
    "default-src 'none'",
    `script-src ${source}`,
    `style-src ${source}`,
    `font-src ${source}`,
    `img-src ${source} data:`,
    "base-uri 'none'",
    "form-action 'none'",
  ].join("; ");
  return `<!DOCTYPE html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta http-equiv="Content-Security-Policy" content="${escape(policy)}">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="referrer" content="no-referrer">
<link rel="stylesheet" href="${escape(options.styleUri)}">
<script type="module" src="${escape(options.scriptUri)}"></script>
<title>Agda Infoview</title>
</head>
<body>
<div id="ag2o-infoview"></div>
</body>
</html>`;
}
