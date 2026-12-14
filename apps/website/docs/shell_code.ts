// Build-time highlighting of the documentation's shell code blocks with the
// playground's code palette. A block marked `language-sh` or `language-shell`
// holds commands; a `language-console` block holds a session in which `$ `
// starts a command and every other line is output, unless the previous
// command line ends with a backslash. The copy button copies the commands
// alone, without prompts or output.

import { code } from "../playground/src/themes";

/** What a span of a shell block is. */
export type ShellKind =
  | "prompt"
  | "command"
  | "flag"
  | "string"
  | "comment"
  | "variable"
  | "operator"
  | "output"
  | "text";

export type ShellToken = { kind: ShellKind; text: string };

/** The shell languages the documentation marks, as `language-<name>`. */
export const shellLanguages = ["sh", "shell", "console"] as const;
export type ShellLanguage = (typeof shellLanguages)[number];

/** Each kind's color, all taken from the Agda palette. */
export const shellColors: Record<Exclude<ShellKind, "text">, string> = {
  prompt: code.symbol,
  command: code.function,
  flag: code.keyword,
  string: code.string,
  comment: code.comment,
  variable: code.module,
  operator: code.symbol,
  output: code.comment,
};

const prompt = "$ ";

// Operators, longest first so `&&` wins over `&`.
const operators = ["&&", "||", ">>", "2>", "$(", "|", ";", "&", ">", "<", "(", ")"];

// After these, the next word names a command.
const commandStarts = new Set(["&&", "||", "|", ";", "&", "(", "$("]);

const wordEnd = /[\s"'|;&<>()$]/;
const assignment = /^[A-Za-z_][A-Za-z0-9_]*=/;
const variable = /^\$(?:\{[^}]*\}?|[A-Za-z_][A-Za-z0-9_]*|[0-9?#@*!$-])/;

/** Split a block into lines of tokens. */
export function tokenizeShell(source: string, language: ShellLanguage): ShellToken[][] {
  let continued = false;
  return source.split("\n").map((line) => {
    const tokens: ShellToken[] = [];
    let rest = line;
    if (!continued && rest.startsWith(prompt)) {
      tokens.push({ kind: "prompt", text: prompt });
      rest = rest.slice(prompt.length);
    } else if (language === "console" && !continued) {
      return line ? [{ kind: "output", text: line }] : [];
    }
    tokens.push(...tokenizeCommand(rest, !continued));
    continued = /(?:^|[^\\])\\$/.test(rest);
    return tokens;
  });
}

function tokenizeCommand(line: string, commandFirst: boolean): ShellToken[] {
  const tokens: ShellToken[] = [];
  const push = (kind: ShellKind, text: string) => {
    const last = tokens[tokens.length - 1];
    if (last?.kind === kind && (kind === "text" || kind === "output")) last.text += text;
    else tokens.push({ kind, text });
  };
  let expectCommand = commandFirst;
  // Within the value of `NAME=value` before a command.
  let assigning = false;
  let at = 0;
  while (at < line.length) {
    const rest = line.slice(at);
    const space = /^\s+/.exec(rest);
    if (space) {
      push("text", space[0]);
      at += space[0].length;
      assigning = false;
      continue;
    }
    if (rest[0] === "#") {
      push("comment", rest);
      break;
    }
    if (rest[0] === "'" || rest[0] === '"') {
      const text = quoted(rest);
      push("string", text);
      at += text.length;
      expectCommand &&= assigning;
      continue;
    }
    if (rest === "\\") {
      push("operator", rest);
      break;
    }
    const operator = operators.find((candidate) => rest.startsWith(candidate));
    if (operator) {
      push("operator", operator);
      at += operator.length;
      if (commandStarts.has(operator)) expectCommand = true;
      continue;
    }
    const name = variable.exec(rest);
    if (name) {
      push("variable", name[0]);
      at += name[0].length;
      expectCommand &&= assigning;
      continue;
    }
    const end = rest.slice(1).search(wordEnd);
    const word = end < 0 ? rest : rest.slice(0, end + 1);
    const binding = assignment.exec(word);
    if (assigning) {
      push("text", word);
    } else if (expectCommand && binding) {
      // `NAME=value command`: the command still comes next.
      push("variable", binding[0].slice(0, -1));
      push("operator", "=");
      push("text", word.slice(binding[0].length));
      assigning = true;
    } else if (expectCommand) {
      push("command", word);
      expectCommand = false;
    } else if (word.startsWith("-")) {
      push("flag", word);
    } else {
      push("text", word);
    }
    at += word.length;
  }
  return tokens;
}

// A quoted string up to its closing quote, or to the end of the line.
function quoted(text: string) {
  const quote = text[0];
  for (let at = 1; at < text.length; at++) {
    if (quote === '"' && text[at] === "\\") at++;
    else if (text[at] === quote) return text.slice(0, at + 1);
  }
  return text;
}

const escape = (text: string) =>
  text.replaceAll("&", "&amp;").replaceAll("<", "&lt;").replaceAll(">", "&gt;");

/** The block as HTML, each token but plain text in a span of class `sh-<kind>`. */
export function renderShell(lines: readonly ShellToken[][]) {
  return lines
    .map((tokens) =>
      tokens
        .map(({ kind, text }) =>
          kind === "text" ? escape(text) : `<span class="sh-${kind}">${escape(text)}</span>`,
        )
        .join(""),
    )
    .join("\n");
}

/** The commands a reader would paste: no prompts and no output lines. */
export function copyableShell(lines: readonly ShellToken[][]) {
  return lines
    .filter((tokens) => !tokens.some(({ kind }) => kind === "output"))
    .map((tokens) =>
      tokens
        .filter(({ kind }) => kind !== "prompt")
        .map(({ text }) => text)
        .join(""),
    )
    .join("\n")
    .replace(/^\n+|\n+$/g, "");
}

/** Rules that give each shell class its color. */
export function shellStyles() {
  return Object.entries(shellColors)
    .map(([kind, color]) => {
      const style =
        kind === "comment"
          ? " font-style: italic;"
          : kind === "prompt"
            ? " user-select: none;"
            : kind === "command"
              ? " font-weight: 500;"
              : "";
      return `.sh-${kind} { color: ${color};${style} }`;
    })
    .join("\n");
}
