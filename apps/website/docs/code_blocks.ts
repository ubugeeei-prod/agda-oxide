// Build-time coloring of the documentation's code blocks. Agda blocks are
// colored by the same checker and palette as the playground: the Wasm
// language server that the playground runs in a worker is loaded once into
// the build's process; each block is opened as a document and its semantic
// tokens are rendered as spans. Shell blocks are colored by an owned
// tokenizer with the same palette.

import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import { codeStyles, decodeTokens, renderCode } from "../playground/src/code_html";
import {
  copyableShell,
  renderShell,
  shellStyles,
  tokenizeShell,
  type ShellLanguage,
} from "./shell_code";

type Receive = (body: string) => string;
type Reply = { result?: Record<string, unknown> };

/** An initialized language server: one per process, shared by every page,
    including pages transformed concurrently, and kept across reloads of the
    configuration, because the server accepts one `initialize`. */
type Session = {
  rpc: (method: string, params: unknown, notification?: boolean) => Reply[];
  tokenTypes: string[];
  documents: number;
};

function languageServer(worker: string): Promise<Session> {
  const global = globalThis as { agxDocsSession?: Promise<Session> };
  global.agxDocsSession ??= startLanguageServer(worker);
  return global.agxDocsSession;
}

async function startLanguageServer(worker: string): Promise<Session> {
  const global = globalThis as { agxReceive?: Receive };
  if (!global.agxReceive) {
    createRequire(import.meta.url)(worker);
    for (let attempt = 0; attempt < 400 && !global.agxReceive; attempt++) {
      await new Promise((resolve) => setTimeout(resolve, 50));
    }
  }
  const receive = global.agxReceive;
  if (!receive) throw new Error(`The language server in ${worker} did not start`);
  let id = 1;
  const rpc = (method: string, params: unknown, notification = false) => {
    const message = notification
      ? { jsonrpc: "2.0", method, params }
      : { jsonrpc: "2.0", id: id++, method, params };
    return JSON.parse(receive(JSON.stringify(message))) as Reply[];
  };
  const [initialized] = rpc("initialize", { capabilities: {} });
  const provider = (initialized?.result?.capabilities as Record<string, unknown> | undefined)
    ?.semanticTokensProvider as { legend: { tokenTypes: string[] } } | undefined;
  if (!provider) throw new Error("The language server has no semantic tokens");
  rpc("initialized", {}, true);
  return { rpc, tokenTypes: provider.legend.tokenTypes, documents: 0 };
}

const unescape = (html: string) =>
  html.replaceAll("&lt;", "<").replaceAll("&gt;", ">").replaceAll("&amp;", "&");

const escapeAttribute = (text: string) =>
  text
    .replaceAll("&", "&amp;")
    .replaceAll('"', "&quot;")
    .replaceAll("<", "&lt;")
    .replaceAll("\n", "&#10;");

/** Color every `sh`, `shell` and `console` block and add the palette. A block
    whose commands differ from its text, because of prompts or output, keeps
    the commands in `data-copy` for the copy button. */
export function colorShellBlocks(html: string) {
  const blocks = /<code class="language-(sh|shell|console)">([\s\S]*?)<\/code>/g;
  if (!blocks.test(html)) return html;
  const colored = html.replace(blocks, (_, language: ShellLanguage, escaped: string) => {
    const text = unescape(escaped);
    const lines = tokenizeShell(text, language);
    const commands = copyableShell(lines);
    const copy = commands === text ? "" : ` data-copy="${escapeAttribute(commands)}"`;
    return `<code class="language-${language}"${copy}>${renderShell(lines)}</code>`;
  });
  return colored.replace("</head>", `<style>\n${shellStyles()}\n</style>\n</head>`);
}

/** Color every `<code class="language-agda">` block and add the palette. */
export async function colorAgdaBlocks(html: string, worker: string) {
  const blocks = /<code class="language-agda">([\s\S]*?)<\/code>/g;
  if (!blocks.test(html)) return html;
  if (!existsSync(worker)) {
    // A development server before the first Wasm build shows plain blocks.
    console.warn(`Agda code blocks stay plain: build ${worker} first`);
    return html;
  }
  const session = await languageServer(worker);
  const { rpc } = session;
  const colored = html.replace(blocks, (_, escaped: string) => {
    const text = unescape(escaped);
    const uri = `file:///docs/Block${session.documents++}.agda`;
    rpc(
      "textDocument/didOpen",
      { textDocument: { uri, languageId: "agda", version: 1, text } },
      true,
    );
    const [reply] = rpc("textDocument/semanticTokens/full", { textDocument: { uri } });
    rpc("textDocument/didClose", { textDocument: { uri } }, true);
    const data = (reply?.result?.data ?? []) as number[];
    const tokens = decodeTokens(data, session.tokenTypes);
    return `<code class="language-agda">${renderCode(text, tokens)}</code>`;
  });
  return colored.replace("</head>", `<style>\n${codeStyles()}\n</style>\n</head>`);
}
