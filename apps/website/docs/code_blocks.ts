// Build-time coloring of the documentation's Agda code blocks with the same
// checker and palette as the playground. The Wasm language server that the
// playground runs in a worker is loaded once into the build's process; each
// block is opened as a document and its semantic tokens are rendered as
// spans.

import { existsSync } from "node:fs";
import { createRequire } from "node:module";
import { codeStyles, decodeTokens, renderCode } from "../playground/src/code_html";

type Receive = (body: string) => string;

async function languageServer(worker: string): Promise<Receive> {
  const global = globalThis as { agxReceive?: Receive };
  if (!global.agxReceive) {
    createRequire(import.meta.url)(worker);
    for (let attempt = 0; attempt < 400 && !global.agxReceive; attempt++) {
      await new Promise((resolve) => setTimeout(resolve, 50));
    }
  }
  if (!global.agxReceive) throw new Error(`The language server in ${worker} did not start`);
  return global.agxReceive;
}

const unescape = (html: string) =>
  html.replaceAll("&lt;", "<").replaceAll("&gt;", ">").replaceAll("&amp;", "&");

/** Color every `<code class="language-agda">` block and add the palette. */
export async function colorAgdaBlocks(html: string, worker: string) {
  const blocks = /<code class="language-agda">([\s\S]*?)<\/code>/g;
  if (!blocks.test(html)) return html;
  if (!existsSync(worker)) {
    // A development server before the first Wasm build shows plain blocks.
    console.warn(`Agda code blocks stay plain: build ${worker} first`);
    return html;
  }
  const receive = await languageServer(worker);
  let id = 1;
  const rpc = (method: string, params: unknown, notification = false) => {
    const message = notification
      ? { jsonrpc: "2.0", method, params }
      : { jsonrpc: "2.0", id: id++, method, params };
    return JSON.parse(receive(JSON.stringify(message))) as {
      result?: Record<string, unknown>;
    }[];
  };
  const [initialized] = rpc("initialize", { capabilities: {} });
  const provider = (initialized.result?.capabilities as Record<string, unknown> | undefined)
    ?.semanticTokensProvider as { legend: { tokenTypes: string[] } } | undefined;
  if (!provider) throw new Error("The language server has no semantic tokens");
  rpc("initialized", {}, true);
  let block = 0;
  const colored = html.replace(blocks, (_, escaped: string) => {
    const text = unescape(escaped);
    const uri = `file:///docs/Block${block++}.agda`;
    rpc(
      "textDocument/didOpen",
      { textDocument: { uri, languageId: "agda", version: 1, text } },
      true,
    );
    const [reply] = rpc("textDocument/semanticTokens/full", { textDocument: { uri } });
    rpc("textDocument/didClose", { textDocument: { uri } }, true);
    const data = (reply?.result?.data ?? []) as number[];
    const tokens = decodeTokens(data, provider.legend.tokenTypes);
    return `<code class="language-agda">${renderCode(text, tokens)}</code>`;
  });
  return colored.replace("</head>", `<style>\n${codeStyles()}\n</style>\n</head>`);
}
