// Messages between the infoview webview and the extension host. The host
// parses everything the webview sends with `parseRequest`: a webview is
// untrusted input, so unknown actions and malformed fields are dropped.

/** Host → webview. */
export type ToWebview =
  | { type: "render"; html: string }
  | { type: "hover"; id: number; title: string; body: string; preview?: string }
  | { type: "paused"; paused: boolean };

export type Action =
  | "give"
  | "refine"
  | "split"
  | "split-var"
  | "auto"
  | "pin"
  | "unpin"
  | "copy"
  | "dismiss"
  | "reveal"
  | "reveal-range"
  | "history"
  | "refresh"
  | "pause";

const actions: ReadonlySet<string> = new Set<Action>([
  "give",
  "refine",
  "split",
  "split-var",
  "auto",
  "pin",
  "unpin",
  "copy",
  "dismiss",
  "reveal",
  "reveal-range",
  "history",
  "refresh",
  "pause",
]);

/** Webview → host. */
export type FromWebview =
  | { type: "ready" }
  | { type: "goto"; loc: number }
  | { type: "hover"; id: number; loc: number }
  | {
      type: "action";
      action: Action;
      goal?: string;
      name?: string;
      pin?: string;
      text?: number;
      index?: number;
      line?: number;
      character?: number;
    };

const maxString = 4096;

function index(value: unknown): number | undefined {
  return typeof value === "number" && Number.isSafeInteger(value) && value >= 0 ? value : undefined;
}

function string(value: unknown): string | undefined {
  return typeof value === "string" && value.length <= maxString ? value : undefined;
}

function defined<T extends object>(object: T): T {
  for (const key of Object.keys(object) as (keyof T)[]) {
    if (object[key] === undefined) delete object[key];
  }
  return object;
}

export function parseRequest(message: unknown): FromWebview | undefined {
  if (typeof message !== "object" || message === null) return undefined;
  const fields = message as Record<string, unknown>;
  switch (fields.type) {
    case "ready":
      return { type: "ready" };
    case "goto": {
      const loc = index(fields.loc);
      return loc === undefined ? undefined : { type: "goto", loc };
    }
    case "hover": {
      const loc = index(fields.loc);
      const id = index(fields.id);
      return loc === undefined || id === undefined ? undefined : { type: "hover", id, loc };
    }
    case "action": {
      const action = fields.action;
      if (typeof action !== "string" || !actions.has(action)) return undefined;
      return defined({
        type: "action",
        action: action as Action,
        goal: string(fields.goal),
        name: string(fields.name),
        pin: string(fields.pin),
        text: index(fields.text),
        index: index(fields.index),
        line: index(fields.line),
        character: index(fields.character),
      });
    }
    default:
      return undefined;
  }
}
