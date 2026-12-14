// Lexical tokens for the visible lines, shown until the checker's semantic
// tokens arrive for the current revision. Token types are the language
// server's, so both sources share one set of highlights.
import { agdaLanguage } from "../../playground/src/agda_language";

export type Token = { start: number; length: number; type: string };

const keywords = new Set(agdaLanguage.keywords as string[]);
const symbols = new Set(["→", "->", "∀", "λ", "\\", "=", ":", "|", "...", "←", "<-"]);
// Agda splits names only at whitespace and these characters.
const word = /[^\s.;{}()@"⦃⦄]+/y;

/** Whether the line starts inside a block comment, and the tokens of the
 * line. `inComment` carries the state from the line before. */
export function lexLine(text: string, inComment: boolean): { tokens: Token[]; inComment: boolean } {
  const tokens: Token[] = [];
  let i = 0;
  if (inComment) {
    const close = text.indexOf("-}");
    if (close < 0)
      return { tokens: [{ start: 0, length: text.length, type: "comment" }], inComment };
    tokens.push({ start: 0, length: close + 2, type: "comment" });
    i = close + 2;
  }
  while (i < text.length) {
    const c = text[i];
    if (c === " " || c === "\t") {
      i++;
    } else if (text.startsWith("--", i) && !/[^\s.;{}()@"]/.test(text[i + 2] ?? " ")) {
      tokens.push({ start: i, length: text.length - i, type: "comment" });
      break;
    } else if (text.startsWith("{-", i)) {
      const pragma = text.startsWith("{-#", i);
      const close = text.indexOf(pragma ? "#-}" : "-}", i + 2);
      const end = close < 0 ? text.length : close + (pragma ? 3 : 2);
      tokens.push({ start: i, length: end - i, type: pragma ? "pragma" : "comment" });
      if (close < 0 && !pragma) return { tokens, inComment: true };
      i = end;
    } else if (text.startsWith("{!", i)) {
      const close = text.indexOf("!}", i + 2);
      const end = close < 0 ? text.length : close + 2;
      tokens.push({ start: i, length: end - i, type: "hole" });
      i = end;
    } else if (c === '"') {
      let j = i + 1;
      while (j < text.length && text[j] !== '"') j += text[j] === "\\" ? 2 : 1;
      tokens.push({ start: i, length: Math.min(j + 1, text.length) - i, type: "string" });
      i = j + 1;
    } else if ("(){};@.⦃⦄".includes(c)) {
      i++;
    } else {
      word.lastIndex = i;
      const name = word.exec(text)?.[0] ?? c;
      const type =
        name === "?"
          ? "hole"
          : keywords.has(name)
            ? "keyword"
            : symbols.has(name)
              ? "operator"
              : /^\d+$/.test(name)
                ? "number"
                : /^Set\d*$|^Prop\d*$/.test(name)
                  ? "sort"
                  : "";
      if (type) tokens.push({ start: i, length: name.length, type });
      i += name.length;
    }
  }
  return { tokens, inComment: false };
}
