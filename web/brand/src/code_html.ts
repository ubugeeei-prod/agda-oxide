// Static Agda code blocks colored like the playground: the language
// server's semantic tokens rendered as spans whose classes name the token
// types, and a style sheet from the playground's palette.

import { semanticColors } from "./code_palette.ts";

/** A decoded semantic token: zero-based line, UTF-16 start and length, type. */
export type CodeToken = { line: number; start: number; length: number; type: string };

/** Decode the protocol's relative encoding with the legend's token types. */
export function decodeTokens(data: readonly number[], types: readonly string[]): CodeToken[] {
  const tokens: CodeToken[] = [];
  let line = 0;
  let start = 0;
  for (let index = 0; index + 4 < data.length; index += 5) {
    const [deltaLine, deltaStart, length, type] = data.slice(index, index + 4);
    line += deltaLine;
    start = deltaLine === 0 ? start + deltaStart : deltaStart;
    tokens.push({ line, start, length, type: types[type] ?? "" });
  }
  return tokens;
}

const escape = (text: string) =>
  text.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");

/** The source as HTML, each token in a span of class `tok-<type>`. */
export function renderCode(text: string, tokens: readonly CodeToken[]) {
  const lines = text.split("\n");
  return lines
    .map((content, line) => {
      let html = "";
      let at = 0;
      for (const token of tokens) {
        if (token.line !== line || token.start < at || !token.type) continue;
        html += escape(content.slice(at, token.start));
        html += `<span class="tok-${token.type}">${escape(
          content.slice(token.start, token.start + token.length),
        )}</span>`;
        at = token.start + token.length;
      }
      return html + escape(content.slice(at));
    })
    .join("\n");
}

/** Rules that give each token class the playground's color. */
export function codeStyles() {
  return Object.entries(semanticColors)
    .map(([type, color]) => {
      const style =
        type === "comment" ? " font-style: italic;" : type === "hole" ? " font-weight: 700;" : "";
      return `.tok-${type} { color: ${color};${style} }`;
    })
    .join("\n");
}
