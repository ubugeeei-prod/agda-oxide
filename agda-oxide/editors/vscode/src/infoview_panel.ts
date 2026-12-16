// The infoview panel: a webview beside the editor that hosts the shared
// infoview of agda-oxide/editors/infoview/. The extension answers the
// host's own messages (connect, reveal), relays the view's `ag2o/` requests
// and commands to the language client, and tells the view about the cursor,
// the theme, the server's capabilities, checks and diagnostics.

import * as path from "node:path";
import * as vscode from "vscode";
import type { Session } from "./client";
import { toRange } from "./goals";
import {
  failure,
  infoviewPage,
  notification,
  relayFailure,
  result,
  routeViewMessage,
  themeKind,
  type JsonRpcId,
} from "./infoview_host";
import type { Range } from "./protocol";

type Cursor = { uri: string; position: vscode.Position; version: number };

export class Infoview implements vscode.Disposable {
  private panel: vscode.WebviewPanel | undefined;
  private editor: vscode.TextEditor | undefined;
  private readonly relayed: string[] = [];
  private closing = false;
  private readonly closed = new vscode.EventEmitter<{ byUser: boolean }>();
  /** Fires when the panel closes; `byUser` unless the extension closed it. */
  readonly onDidClose = this.closed.event;
  private readonly disposables: vscode.Disposable[] = [];

  constructor(
    private readonly context: vscode.ExtensionContext,
    private readonly session: Session,
  ) {
    this.disposables.push(
      vscode.window.onDidChangeTextEditorSelection((event) => {
        if (event.textEditor.document.languageId === "agda") this.follow(event.textEditor);
      }),
      vscode.window.onDidChangeActiveTextEditor((editor) => {
        if (editor?.document.languageId === "agda") this.follow(editor);
      }),
      vscode.window.onDidChangeActiveColorTheme((theme) =>
        this.post(notification("infoview/theme", { kind: themeKind(theme.kind) })),
      ),
      session.onDidChangeState((state) => {
        if (state === "running") {
          this.post(
            notification("infoview/capabilities", { capabilities: session.rawCapabilities }),
          );
        }
      }),
      session.onDidCheck((check) => this.post(notification("ag2o/didCheck", check))),
      session.onDidPublishDiagnostics((published) =>
        this.post(notification("textDocument/publishDiagnostics", published)),
      ),
    );
  }

  get visible(): boolean {
    return this.panel !== undefined;
  }

  /** Methods the view had relayed, latest last, for the end-to-end tests. */
  get relayedMethods(): readonly string[] {
    return this.relayed;
  }

  toggle(): void {
    if (this.panel === undefined) this.open();
    else this.panel.dispose();
  }

  /** Shows `position` of `uri` in the editor and the infoview there. */
  async revealAt(uri: vscode.Uri, position: vscode.Position): Promise<void> {
    const editor = await vscode.window.showTextDocument(uri, {
      selection: new vscode.Range(position, position),
      preserveFocus: false,
    });
    this.follow(editor);
    this.open();
  }

  open(): void {
    if (this.panel !== undefined) {
      this.panel.reveal(undefined, true);
      return;
    }
    this.editor ??= vscode.window.activeTextEditor;
    const bundle = vscode.Uri.file(path.join(this.context.extensionPath, "infoview"));
    const panel = vscode.window.createWebviewPanel(
      "ag2o.infoview",
      "Agda Infoview",
      { viewColumn: vscode.ViewColumn.Beside, preserveFocus: true },
      { enableScripts: true, retainContextWhenHidden: true, localResourceRoots: [bundle] },
    );
    panel.iconPath = vscode.Uri.file(path.join(this.context.extensionPath, "media", "icon.svg"));
    const webview = panel.webview;
    webview.onDidReceiveMessage((message: unknown) => void this.receive(message));
    webview.html = infoviewPage({
      cspSource: webview.cspSource,
      scriptUri: webview.asWebviewUri(vscode.Uri.joinPath(bundle, "infoview.js")).toString(),
      styleUri: webview.asWebviewUri(vscode.Uri.joinPath(bundle, "infoview.css")).toString(),
    });
    panel.onDidDispose(() => {
      this.panel = undefined;
      // Only the extension's own disposal is not the reader's choice.
      this.closed.fire({ byUser: !this.closing });
      this.closing = false;
    });
    this.panel = panel;
  }

  private cursor(): Cursor | undefined {
    const editor = this.editor;
    if (editor === undefined || editor.document.isClosed) return undefined;
    return {
      uri: editor.document.uri.toString(),
      position: editor.selection.active,
      version: editor.document.version,
    };
  }

  private follow(editor: vscode.TextEditor): void {
    this.editor = editor;
    const cursor = this.cursor();
    if (cursor !== undefined) this.post(notification("infoview/cursor", cursor));
  }

  private post(message: object): void {
    void this.panel?.webview.postMessage(message);
  }

  private async receive(message: unknown): Promise<void> {
    const routed = routeViewMessage(message, this.session.supported.commands);
    switch (routed.kind) {
      case "ignore":
        return;
      case "reject":
        this.post(failure(routed.id, routed.code, routed.message));
        return;
      case "connect":
        this.post(
          result(routed.id, {
            capabilities: this.session.rawCapabilities,
            cursor: this.cursor(),
            theme: themeKind(vscode.window.activeColorTheme.kind),
            host: { name: "vscode", reveal: true },
          }),
        );
        return;
      case "reveal":
        await this.reveal(routed.id, routed.uri, routed.range, routed.takeFocus);
        return;
      case "forward":
        try {
          const reply = await this.session.relay(routed.method, routed.params);
          this.relayed.push(routed.method);
          this.post(result(routed.id, reply));
        } catch (error) {
          this.post(relayFailure(routed.id, error));
        }
    }
  }

  private async reveal(
    id: JsonRpcId,
    uri: string,
    range: Range,
    takeFocus: boolean,
  ): Promise<void> {
    try {
      const column = this.editor?.viewColumn ?? vscode.ViewColumn.One;
      await vscode.window.showTextDocument(vscode.Uri.parse(uri, true), {
        viewColumn: column,
        selection: toRange(range),
        preserveFocus: !takeFocus,
      });
      this.post(result(id, null));
    } catch (error) {
      this.post(relayFailure(id, error));
    }
  }

  dispose(): void {
    this.closing = true;
    this.panel?.dispose();
    this.closed.dispose();
    for (const disposable of this.disposables) disposable.dispose();
  }
}
