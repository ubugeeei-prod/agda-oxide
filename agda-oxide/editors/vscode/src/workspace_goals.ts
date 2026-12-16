// Goals in the workspace's Agda files that are not open, found by the
// lexical scan of each file on disk, so the goal tree covers the whole
// workspace. Open documents take their goals from the goal store instead.
// The scan is bounded in files and bytes, and a watcher keeps it current.

import * as vscode from "vscode";
import { scannedGoals } from "./holes";
import type { Goal } from "./protocol";

/** At most this many files are scanned, and none larger than `maxBytes`. */
const maxFiles = 2000;
const maxBytes = 1 << 20;
const excluded = "**/{node_modules,_build,_opam,dist,.git}/**";

export class WorkspaceGoals implements vscode.Disposable {
  private readonly files = new Map<string, { uri: vscode.Uri; goals: Goal[] }>();
  private readonly changed = new vscode.EventEmitter<void>();
  private readonly disposables: vscode.Disposable[] = [];
  private readonly decoder = new TextDecoder("utf-8", { fatal: false });

  /** Fires when a file's goals change. */
  readonly onDidChange = this.changed.event;

  constructor() {
    const watcher = vscode.workspace.createFileSystemWatcher("**/*.agda");
    this.disposables.push(
      watcher,
      watcher.onDidCreate((uri) => void this.scanFile(uri, true)),
      watcher.onDidChange((uri) => void this.scanFile(uri, true)),
      watcher.onDidDelete((uri) => {
        if (this.files.delete(uri.toString())) this.changed.fire();
      }),
      vscode.workspace.onDidChangeConfiguration((event) => {
        if (event.affectsConfiguration("ag2o.goals.workspaceScan")) void this.scan();
      }),
    );
    void this.scan();
  }

  private get enabled(): boolean {
    return vscode.workspace.getConfiguration("ag2o").get<boolean>("goals.workspaceScan") !== false;
  }

  /** Rescans every Agda file of the workspace. */
  async scan(): Promise<void> {
    this.files.clear();
    if (this.enabled) {
      const uris = await vscode.workspace.findFiles("**/*.agda", excluded, maxFiles);
      await Promise.all(uris.map((uri) => this.scanFile(uri, false)));
    }
    this.changed.fire();
  }

  private async scanFile(uri: vscode.Uri, notify: boolean): Promise<void> {
    if (!this.enabled) return;
    const key = uri.toString();
    try {
      const stat = await vscode.workspace.fs.stat(uri);
      if (stat.size > maxBytes) return;
      const goals = scannedGoals(this.decoder.decode(await vscode.workspace.fs.readFile(uri)));
      if (goals.length > 0) this.files.set(key, { uri, goals });
      else this.files.delete(key);
    } catch {
      // A file removed or unreadable since it was found has no goals.
      this.files.delete(key);
    }
    if (notify) this.changed.fire();
  }

  /** Files with goals, other than those `open` holds. */
  entries(open: (uri: vscode.Uri) => boolean): { uri: vscode.Uri; goals: Goal[] }[] {
    return [...this.files.values()].filter((entry) => !open(entry.uri));
  }

  dispose(): void {
    for (const disposable of this.disposables) disposable.dispose();
    this.changed.dispose();
  }
}
