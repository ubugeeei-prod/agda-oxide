// The infoview's host: a webview beside the editor that follows the cursor.
// It asks the server for `ag2o/infoview`, keeps pins and the proof-state
// history, renders with infoview_html.ts, and turns the webview's messages
// into editor commands. The rendering is the interim one; the shared
// infoview app of agda-oxide/editors/infoview/ replaces it when it lands.

import { randomBytes } from "node:crypto";
import * as path from "node:path";
import * as vscode from "vscode";
import type { Session } from "./client";
import { commandById, type GoalActions } from "./goal_actions";
import { toRange, type GoalStore } from "./goals";
import {
  infoviewPage,
  renderInfoview,
  type HistoryEntry,
  type InfoviewState,
  type Pin,
  type Result,
} from "./infoview_html";
import { parseRequest, type FromWebview, type ToWebview } from "./infoview_messages";
import type { Display, Goal, Location, WireDiagnostic } from "./protocol";
import type { Refs } from "./render";

const historyLimit = 30;

export class Infoview implements vscode.Disposable {
  private panel: vscode.WebviewPanel | undefined;
  private editor: vscode.TextEditor | undefined;
  private refs: Refs | undefined;
  private html: string | undefined;
  private paused = false;
  private result: Result | undefined;
  private pins: Pin[] = [];
  private history: HistoryEntry[] = [];
  private shown: { uri: string; goal: Goal } | undefined;
  private previous: Goal | undefined;
  private timer: ReturnType<typeof setTimeout> | undefined;
  private generation = 0;
  private readonly disposables: vscode.Disposable[] = [];

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly session: Session,
    private readonly goals: GoalStore,
    private readonly actions: GoalActions,
  ) {
    this.disposables.push(
      vscode.window.onDidChangeTextEditorSelection((event) => {
        if (event.textEditor.document.languageId === "agda") this.follow(event.textEditor);
      }),
      vscode.window.onDidChangeActiveTextEditor((editor) => {
        if (editor?.document.languageId === "agda") this.follow(editor);
      }),
      vscode.languages.onDidChangeDiagnostics(() => this.schedule()),
      goals.onDidChange(() => this.schedule()),
      session.onDidChangeState(() => this.schedule()),
    );
  }

  /** The last HTML sent to the webview, for the end-to-end tests. */
  get rendered(): string | undefined {
    return this.html;
  }

  get visible(): boolean {
    return this.panel !== undefined;
  }

  toggle(): void {
    if (this.panel === undefined) this.open();
    else this.panel.dispose();
  }

  open(): void {
    if (this.panel !== undefined) {
      this.panel.reveal(undefined, true);
      return;
    }
    const media = vscode.Uri.file(path.join(this.context.extensionPath, "media"));
    const out = vscode.Uri.file(path.join(this.context.extensionPath, "out"));
    const panel = vscode.window.createWebviewPanel(
      "ag2o.infoview",
      "Agda Infoview",
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
      { enableScripts: true, retainContextWhenHidden: true, localResourceRoots: [media, out] },
    );
    panel.iconPath = vscode.Uri.file(path.join(this.context.extensionPath, "media", "icon.svg"));
    const webview = panel.webview;
    webview.html = infoviewPage({
      nonce: randomBytes(16).toString("base64"),
      cspSource: webview.cspSource,
      styleUri: webview.asWebviewUri(vscode.Uri.joinPath(media, "infoview.css")).toString(),
      scriptUri: webview.asWebviewUri(vscode.Uri.joinPath(out, "infoview.js")).toString(),
    });
    panel.onDidDispose(() => {
      this.panel = undefined;
      this.refs = undefined;
    });
    webview.onDidReceiveMessage((message: unknown) => {
      const request = parseRequest(message);
      if (request !== undefined) void this.handle(request);
    });
    this.panel = panel;
    this.editor ??= vscode.window.activeTextEditor;
  }

  /** Shows a command's result above the goal. */
  showResult(title: string, display: Display, error = false): void {
    this.result = error ? { title, display, error } : { title, display };
    this.open();
    this.schedule(0);
  }

  private follow(editor: vscode.TextEditor): void {
    if (this.paused) return;
    this.editor = editor;
    this.schedule();
  }

  private schedule(delay?: number): void {
    if (this.panel === undefined) return;
    clearTimeout(this.timer);
    const configured =
      vscode.workspace.getConfiguration("ag2o").get<number>("infoview.debounceMs") ?? 80;
    this.timer = setTimeout(() => void this.update(), delay ?? configured);
  }

  private post(message: ToWebview): void {
    void this.panel?.webview.postMessage(message);
  }

  private async update(): Promise<void> {
    const panel = this.panel;
    const editor = this.editor;
    if (panel === undefined) return;
    const generation = ++this.generation;
    const state: InfoviewState = {
      connected: this.session.supported.infoview,
      status:
        this.session.state === "running"
          ? "ready"
          : this.session.state === "starting"
            ? "starting"
            : "stopped",
      diagnostics: [],
      messages: [],
      goals: [],
      pins: this.refreshedPins(),
      history: this.history,
      actions: this.session.supported.commands,
      ...(this.result === undefined ? {} : { result: this.result }),
    };
    if (editor !== undefined && !editor.document.isClosed) {
      const document = editor.document;
      const position = editor.selection.active;
      state.file = path.basename(document.uri.fsPath);
      const entry = this.goals.get(document.uri);
      state.goals = entry?.goals ?? [];
      if (entry !== undefined && entry.version !== document.version) state.status = "checking";
      try {
        const reply = await this.session.infoview(document.uri, position);
        if (generation !== this.generation) return;
        if (reply !== undefined && reply.version === document.version) {
          if (reply.goal !== undefined) state.goal = reply.goal;
          if (reply.term !== undefined) state.term = reply.term;
          state.diagnostics = reply.diagnostics;
          state.messages = reply.messages;
        } else {
          this.localState(state, document, position);
        }
      } catch (error) {
        if (generation !== this.generation) return;
        this.localState(state, document, position);
        state.messages = [
          {
            severity: 2,
            text: `ag2o/infoview: ${error instanceof Error ? error.message : String(error)}`,
          },
        ];
      }
      this.track(document.uri.toString(), state);
    }
    const rendered = renderInfoview(state);
    this.refs = rendered.refs;
    this.html = rendered.html;
    this.post({ type: "render", html: rendered.html });
  }

  /** Fills `state` from the editor alone, for servers without ag2o/infoview. */
  private localState(
    state: InfoviewState,
    document: vscode.TextDocument,
    position: vscode.Position,
  ): void {
    const goal = this.goals.goalAt(document, position);
    if (goal !== undefined) state.goal = goal;
    state.diagnostics = vscode.languages
      .getDiagnostics(document.uri)
      .filter((diagnostic) => diagnostic.range.contains(position))
      .map(toWire);
  }

  /** Remembers the goal shown, for the diff and the history. */
  private track(uri: string, state: InfoviewState): void {
    const goal = state.goal;
    if (goal === undefined) return;
    const shown = this.shown;
    const same =
      shown !== undefined &&
      shown.uri === uri &&
      (shown.goal.id === goal.id || shown.goal.range.start.line === goal.range.start.line);
    if (same && shown.goal.type.text !== goal.type.text) {
      this.previous = shown.goal;
      this.history = [
        { label: `?${shown.goal.id} ${new Date().toLocaleTimeString()}`, goal: shown.goal },
        ...this.history,
      ].slice(0, historyLimit);
    } else if (!same) {
      this.previous = undefined;
    }
    if (this.previous !== undefined) state.previous = this.previous;
    state.history = this.history;
    this.shown = { uri, goal };
  }

  private refreshedPins(): Pin[] {
    this.pins = this.pins.map((pin) => {
      const entry = this.goals.get(vscode.Uri.parse(pin.uri));
      const match = entry?.goals.find(
        (goal) => goal.range.start.line === pin.goal.range.start.line,
      );
      if (match === undefined || entry?.source !== "server") return { ...pin, stale: true };
      return { ...pin, goal: match, stale: false };
    });
    return this.pins;
  }

  private async handle(request: FromWebview): Promise<void> {
    if (request.type === "ready") {
      this.post({ type: "paused", paused: this.paused });
      this.schedule(0);
      return;
    }
    if (request.type === "goto") {
      const location = this.refs?.locations[request.loc];
      if (location !== undefined) await this.openLocation(location);
      return;
    }
    if (request.type === "hover") {
      const location = this.refs?.locations[request.loc];
      if (location !== undefined) await this.hover(request.id, location);
      return;
    }
    const editor = this.editor;
    switch (request.action) {
      case "give":
      case "refine":
      case "auto":
      case "split": {
        if (editor === undefined || request.goal === undefined) return;
        const id = {
          give: "ag2o.goal.give",
          refine: "ag2o.goal.refine",
          auto: "ag2o.goal.auto",
          split: "ag2o.goal.caseSplit",
        }[request.action];
        await this.actions.run(commandById(id), { editor, goal: request.goal });
        return;
      }
      case "split-var":
        if (editor === undefined || request.goal === undefined || request.name === undefined)
          return;
        await this.actions.run(commandById("ag2o.goal.caseSplit"), {
          editor,
          goal: request.goal,
          expression: request.name,
        });
        return;
      case "pin": {
        const goal =
          editor === undefined
            ? undefined
            : this.goals.get(editor.document.uri)?.goals.find((g) => g.id === request.goal);
        if (editor === undefined || goal === undefined) return;
        const uri = editor.document.uri.toString();
        const label = `${path.basename(editor.document.uri.fsPath)}:${goal.range.start.line + 1}`;
        this.pins = [
          ...this.pins,
          { key: `${uri}#${goal.range.start.line}:${Date.now()}`, uri, label, goal, stale: false },
        ];
        this.schedule(0);
        return;
      }
      case "unpin":
        this.pins = this.pins.filter((pin) => pin.key !== request.pin);
        this.schedule(0);
        return;
      case "copy": {
        const text = request.text === undefined ? undefined : this.refs?.texts[request.text];
        if (text !== undefined) await vscode.env.clipboard.writeText(text);
        return;
      }
      case "dismiss":
        this.result = undefined;
        this.schedule(0);
        return;
      case "reveal": {
        if (editor === undefined) return;
        const goal = this.goals.get(editor.document.uri)?.goals.find((g) => g.id === request.goal);
        if (goal === undefined) return;
        const shown = await vscode.window.showTextDocument(editor.document, editor.viewColumn);
        shown.selection = new vscode.Selection(
          toRange(goal.range).start,
          toRange(goal.range).start,
        );
        shown.revealRange(
          toRange(goal.range),
          vscode.TextEditorRevealType.InCenterIfOutsideViewport,
        );
        return;
      }
      case "reveal-range": {
        if (editor === undefined || request.line === undefined) return;
        const position = new vscode.Position(request.line, request.character ?? 0);
        const shown = await vscode.window.showTextDocument(editor.document, editor.viewColumn);
        shown.selection = new vscode.Selection(position, position);
        shown.revealRange(new vscode.Range(position, position));
        return;
      }
      case "history": {
        const entry = request.index === undefined ? undefined : this.history[request.index];
        if (entry !== undefined) this.showResult(`History · ${entry.label}`, entry.goal.type);
        return;
      }
      case "refresh":
        if (editor !== undefined) await this.goals.refresh(editor.document.uri);
        this.schedule(0);
        return;
      case "pause":
        this.paused = !this.paused;
        this.post({ type: "paused", paused: this.paused });
        if (!this.paused) this.schedule(0);
        return;
    }
  }

  private async openLocation(location: Location): Promise<void> {
    const uri = vscode.Uri.parse(location.uri);
    const column = this.editor?.viewColumn ?? vscode.ViewColumn.One;
    await vscode.window.showTextDocument(uri, {
      viewColumn: column,
      selection: toRange(location.range),
    });
  }

  private async hover(id: number, location: Location): Promise<void> {
    const uri = vscode.Uri.parse(location.uri);
    const range = toRange(location.range);
    let title = path.basename(uri.path);
    let body = "";
    let preview: string | undefined;
    try {
      const document = await vscode.workspace.openTextDocument(uri);
      title = `${document.getText(range) || title} · ${path.basename(uri.path)}:${range.start.line + 1}`;
      const last = Math.min(document.lineCount - 1, range.start.line + 5);
      preview = document.getText(
        new vscode.Range(range.start.line, 0, last, document.lineAt(last).text.length),
      );
      const hovers = await vscode.commands.executeCommand<vscode.Hover[]>(
        "vscode.executeHoverProvider",
        uri,
        range.start,
      );
      body = (hovers ?? [])
        .flatMap((hover) => hover.contents)
        .map((content) =>
          typeof content === "string" ? content : "value" in content ? content.value : "",
        )
        .join("\n")
        .slice(0, 2000);
    } catch {
      // A location the editor cannot open still gets its title.
    }
    this.post({ type: "hover", id, title, body, ...(preview === undefined ? {} : { preview }) });
  }

  dispose(): void {
    clearTimeout(this.timer);
    this.panel?.dispose();
    for (const disposable of this.disposables) disposable.dispose();
  }
}

function toWire(diagnostic: vscode.Diagnostic): WireDiagnostic {
  const range = diagnostic.range;
  return {
    range: {
      start: { line: range.start.line, character: range.start.character },
      end: { line: range.end.line, character: range.end.character },
    },
    severity: (diagnostic.severity + 1) as WireDiagnostic["severity"],
    message: diagnostic.message,
  };
}
