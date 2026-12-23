// A host that plays the editor and the language server for the demo page
// and the browser tests: a small Agda file whose goals change as the reader
// gives and refines, a cubical square, and an optional huge context
// (`?context=N`). It installs `globalThis.ag2oInfoviewHost` before the
// infoview script runs.

import type { EmbeddedHost } from "./host";
import type {
  Capabilities,
  ContextEntry,
  Cursor,
  Display,
  Goal,
  Message,
  Span,
  Theme,
} from "./protocol";
import { applyVscodeTheme } from "./vscode_themes";

const uri = "file:///demo/Demo.agda";

const kinds: Record<string, [Span["kind"], number?]> = {
  Nat: ["datatype", 1],
  zero: ["constructor", 1],
  suc: ["constructor", 1],
  "_+_": ["function", 1],
  "+": ["function", 1],
  "≡": ["datatype", 2],
  refl: ["constructor", 2],
  cong: ["function", 4],
  Square: ["function", 3],
  "∨": ["function", 3],
  I: ["postulate", 3],
  A: ["bound"],
  n: ["bound"],
  m: ["bound"],
  x: ["bound"],
  y: ["bound"],
  p: ["bound"],
  i: ["bound"],
  j: ["bound"],
};

/** A display whose known words carry spans. */
export const display = (text: string): Display => {
  const spans: Span[] = [];
  for (const match of text.matchAll(/[^\s(){}]+/gu)) {
    const known = kinds[match[0]];
    if (!known) continue;
    const [kind, line] = known;
    spans.push({
      start: match.index,
      end: match.index + match[0].length,
      kind,
      term: kind === "bound" ? undefined : `t:${match[0]}`,
      definition:
        line === undefined
          ? undefined
          : { uri, range: { start: { line, character: 0 }, end: { line, character: 4 } } },
    });
  }
  return { text, spans };
};

const entry = (name: string, type: string, extra: Partial<ContextEntry> = {}): ContextEntry => ({
  name,
  type: display(type),
  kind: "local",
  ...extra,
});

type DemoGoal = Omit<Goal, "id"> & { name: string };

const at = (line: number, start: number, end: number) => ({
  start: { line, character: start },
  end: { line, character: end },
});

const square: DemoGoal = {
  name: "square",
  range: at(10, 15, 21),
  type: display("Square p refl refl p"),
  context: [
    entry("A", "Set"),
    entry("x", "A"),
    entry("y", "A"),
    entry("p", "x ≡ y"),
    entry("i", "I"),
    entry("j", "I"),
  ],
  boundary: ["i = i0 ⊢ p j", "i = i1 ⊢ y", "j = i0 ⊢ p i", "j = i1 ⊢ y"].map(display),
};

const query = new URLSearchParams(location.search);
const huge = Number(query.get("context") ?? 0);
/** `?vscode=light|dark|hc` dresses the page as a VS Code webview. */
let vscodeTheme: Theme | undefined;
const many = Array.from({ length: Math.min(huge, 100_000) }, (_, k) =>
  entry(`h${k}`, k % 2 ? "Nat" : `h${k - 1} ≡ h${k - 1}`),
);

/** The document's states: each give or refine moves to a new version. */
const states: Record<string, DemoGoal[]> = {
  start: [
    {
      name: "zero",
      range: at(6, 21, 27),
      type: display("zero ≡ zero"),
      context: [...many],
      contents: "",
    },
    {
      name: "suc",
      range: at(7, 21, 50),
      type: display("suc (n + zero) ≡ suc n"),
      context: [entry("n", "Nat"), entry(".h", "Nat", { hidden: true }), ...many],
      contents: "cong suc (+-identity n)",
    },
    square,
  ],
};
states.zeroGiven = states.start.slice(1);
states.refined = [
  {
    name: "suc",
    range: at(7, 30, 36),
    type: display("n + zero ≡ n"),
    context: [entry("n", "Nat"), entry("m", "Nat"), entry(".h", "Nat", { hidden: true })],
    contents: "",
  },
  square,
];

const capabilities: Capabilities = {
  version: 1,
  infoview: true,
  explore: true,
  synthesis: true,
  commands: [
    "ag2o.give",
    "ag2o.refine",
    "ag2o.caseSplit",
    "ag2o.auto",
    "ag2o.inferType",
    "ag2o.normalize",
    "ag2o.goalTypeAndContext",
  ],
};

const listeners: ((message: Message) => void)[] = [];
const send = (message: Message) =>
  queueMicrotask(() => listeners.forEach((listener) => listener(message)));
const notify = (method: string, params: unknown) => send({ jsonrpc: "2.0", method, params });

let version = 1;
let state = "start";
let cursor: Cursor = { uri, position: { line: 6, character: 23 }, version };
const goals = (): Goal[] =>
  states[state].map((goal, k) => ({
    id: String(k),
    range: goal.range,
    type: goal.type,
    context: goal.context,
    boundary: goal.boundary,
    contents: goal.contents,
  }));
const inside = (goal: Goal, position: Cursor["position"]) =>
  goal.range.start.line === position.line &&
  goal.range.start.character <= position.character &&
  position.character <= goal.range.end.character;

/** Messages the page sent, for the browser tests. */
export const sent: Message[] = [];

/** What a hover says at the definitions on some lines of the demo file. */
const signatures: Record<number, string> = {
  1: "```agda\ndata Nat : Set\n```",
  2: "```agda\ndata _≡_ {A : Set} (x : A) : A → Set\n```",
};

/** The state an edit of the goal `name` leads to, if the demo knows it. */
const edited = (command: string, name: string, expression: unknown): string | undefined => {
  if (command === "ag2o.give" && name === "zero" && expression === "refl") return "zeroGiven";
  if (command === "ag2o.refine" && name === "suc" && state !== "refined") return "refined";
  return undefined;
};

const execute = (command: string, argument: Record<string, unknown>): unknown => {
  if (argument.version !== version) throw { code: -32602, message: "stale document version" };
  const goal = goals().find((g) => g.id === argument.goal);
  if (!goal) throw { code: -32602, message: "unknown goal" };
  if (command === "ag2o.inferType") return { result: display("Nat") };
  if (command === "ag2o.normalize") return { result: display("suc n ≡ suc n") };
  const name = states[state][Number(goal.id)].name;
  const next = edited(command, name, argument.expression);
  if (next === undefined) {
    const expression = typeof argument.expression === "string" ? argument.expression : "";
    throw { code: -32803, message: `cannot ${command.slice(5)} ${expression} here` };
  }
  state = next;
  version++;
  const first = goals().find((g) => states[state][Number(g.id)].name === name) ?? goals()[0];
  cursor = { uri, position: first.range.start, version };
  notify("ag2o/didCheck", { uri, version, goalCount: goals().length });
  notify("infoview/cursor", cursor);
  return { applied: true };
};

const answer = (method: string, params: Record<string, unknown>): unknown => {
  switch (method) {
    case "infoview/connect":
      return { capabilities, cursor, theme: vscodeTheme, host: { name: "demo", reveal: true } };
    case "ag2o/goals":
      return { version, goals: goals() };
    case "ag2o/infoview": {
      const position = params.position as Cursor["position"];
      return {
        version,
        goal: goals().find((goal) => inside(goal, position)),
        diagnostics: [],
        messages: [],
      };
    }
    case "textDocument/hover": {
      const line = (params.position as Cursor["position"]).line;
      return signatures[line] ? { contents: { kind: "markdown", value: signatures[line] } } : null;
    }
    case "ag2o/fills": {
      const position = params.position as Cursor["position"];
      const goal = goals().find((g) => inside(g, position));
      const name = goal && states[state][Number(goal.id)].name;
      return {
        version,
        range: goal?.range,
        fills: name === "zero" ? [{ text: "refl", replacement: "refl", cost: 1 }] : [],
        rejected: name === "zero" ? [{ text: "zero", reason: "type mismatch" }] : [],
        steps: 12,
      };
    }
    case "ag2o/explore": {
      const name = String(params.term).slice(2);
      if (params.action === "implicit" && name === "≡")
        return { display: display("_≡_ {A = Nat}") };
      if (params.action === "unfold" && name === "+") return { display: display("λ m n → m + n") };
      return { display: display(name) };
    }
    case "infoview/reveal":
      cursor = { uri, position: (params.range as Goal["range"]).start, version };
      document.dispatchEvent(new CustomEvent("demo-reveal", { detail: params }));
      notify("infoview/cursor", cursor);
      return null;
    case "workspace/executeCommand": {
      const { command, arguments: args } = params as {
        command: string;
        arguments: Record<string, unknown>[];
      };
      return execute(command, args[0]);
    }
    default:
      throw { code: -32601, message: `unknown method ${method}` };
  }
};

const host: EmbeddedHost = {
  name: "demo",
  send(message) {
    sent.push(message);
    if (!("method" in message) || !("id" in message)) return;
    try {
      const result = answer(message.method, (message.params ?? {}) as Record<string, unknown>);
      send({ jsonrpc: "2.0", id: message.id, result });
    } catch (error) {
      const { code, message: text } = error as { code: number; message: string };
      send({ jsonrpc: "2.0", id: message.id, error: { code, message: text } });
    }
  },
  onMessage(handler) {
    listeners.push(handler);
  },
};

/** Move the demo editor's cursor, as an editor host does. */
export const moveCursor = (line: number, character: number) => {
  cursor = { uri, position: { line, character }, version };
  notify("infoview/cursor", cursor);
};

const scope = globalThis as unknown as Record<string, unknown>;
scope.ag2oInfoviewHost = host;
scope.ag2oDemo = { moveCursor, sent, notify, goals, uri };

/** The demo editor's text in each state. */
const source = (current: string) => [
  "module Demo where",
  "open import Agda.Builtin.Nat using (Nat; zero; suc; _+_)",
  "open import Agda.Builtin.Equality using (_≡_; refl)",
  "open import Cubical.Foundations.Prelude using (I; Square; _∨_)",
  "",
  "+-identity : (n : Nat) → n + zero ≡ n",
  current === "start" ? "+-identity zero    = {!  !}" : "+-identity zero    = refl",
  current === "refined"
    ? "+-identity (suc n) = cong suc {!  !}"
    : "+-identity (suc n) = {! cong suc (+-identity n) !}",
  "",
  "square : {A : Set} {x y : A} (p : x ≡ y) → Square p refl refl p",
  "square p i j = {!  !}",
];

/** Show the demo editor in `#demo-editor`: a click moves the cursor. */
const showEditor = () => {
  const editor = document.getElementById("demo-editor");
  if (!editor) return;
  const render = () => {
    editor.replaceChildren(
      ...source(state).map((text, line) => {
        const row = document.createElement("div");
        row.className = line === cursor.position.line ? "line current" : "line";
        row.dataset.line = String(line);
        row.textContent = text || " ";
        return row;
      }),
    );
  };
  editor.addEventListener("click", (event) => {
    const row = (event.target as Element).closest<HTMLElement>("[data-line]");
    if (!row) return;
    const selection = getSelection();
    const character = selection?.focusNode?.parentElement === row ? selection.focusOffset : 0;
    moveCursor(Number(row.dataset.line), character);
  });
  listeners.push((message) => {
    if ("method" in message && message.method === "infoview/cursor") queueMicrotask(render);
  });
  render();
};

const start = () => {
  vscodeTheme = applyVscodeTheme(query.get("vscode") ?? "");
  showEditor();
};

if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", start);
else start();
