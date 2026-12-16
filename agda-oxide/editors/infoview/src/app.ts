// The infoview: follows the editor's cursor through the host, asks the
// server for the state there, records every distinct state on the timeline,
// and renders the live state or the one the reader scrubbed to.

import { renderDisplay } from "./display";
import { button, h, lineColumn } from "./dom";
import { CommandBar } from "./command_bar";
import { renderFills, type FillsResult, type Search } from "./fills_view";
import { renderGoal, type RenderedGoal } from "./goal_view";
import { Rpc, RpcError, type Transport } from "./host";
import { installKeys } from "./keys";
import { hoverText, installNames, type ExploreAction } from "./names";
import {
  fileName,
  sameCursor,
  type Capabilities,
  type Connection,
  type Cursor,
  type Diagnostic,
  type Display,
  type Goal,
  type GoalsResult,
  type InfoviewResult,
  type Location,
  type Theme,
} from "./protocol";
import { renderGoalList, renderMessages, renderTerm, sparkline } from "./sections";
import { Timeline } from "./timeline";

/** One state of the timeline. */
export type Snapshot = {
  cursor: Cursor;
  info?: InfoviewResult;
  goals?: GoalsResult;
  /** Diagnostics a server without `ag2o/infoview` published at the cursor. */
  published?: Diagnostic[];
};

const snapshotKey = (snapshot: Snapshot) =>
  JSON.stringify([
    snapshot.cursor.uri,
    snapshot.info?.version,
    snapshot.info?.goal && [
      snapshot.info.goal.id,
      snapshot.info.goal.type.text,
      snapshot.info.goal.context.map((e) => [e.name, e.type.text, e.value?.text]),
    ],
    snapshot.info?.term?.type.text,
    snapshot.info?.diagnostics.map((d) => d.message),
    snapshot.info?.messages.map((m) => m.text),
    snapshot.goals?.goals.map((goal) => goal.type.text),
    snapshot.published?.map((d) => d.message),
  ]);

const fillsKey = (snapshot: Snapshot, goal: Goal) =>
  `${snapshot.cursor.uri}|${snapshot.info?.version}|${goal.id}`;

const contains = (outer: Goal["range"], position: Goal["range"]["start"]) =>
  (outer.start.line < position.line ||
    (outer.start.line === position.line && outer.start.character <= position.character)) &&
  (position.line < outer.end.line ||
    (position.line === outer.end.line && position.character <= outer.end.character));

export class Infoview {
  readonly root: HTMLElement;
  readonly rpc: Rpc;
  capabilities: Capabilities | null = null;
  connection: Connection | undefined;
  readonly timeline = new Timeline<Snapshot>(256);
  /** The timeline index shown, or `undefined` for the live state. */
  viewing: number | undefined;
  cursor: Cursor | undefined;
  query = "";
  showHidden = false;
  innermostFirst = true;
  tree = false;
  results: { label: string; display?: Display; error?: string }[] = [];
  goalView: RenderedGoal | undefined;
  #ticket = 0;
  #goalsCache: GoalsResult & { uri: string } = { uri: "", version: Number.NaN, goals: [] };
  #published = new Map<string, Diagnostic[]>();
  #fills = new Map<string, Search>();
  #signatures = new Map<string, Promise<string | undefined>>();
  #scheduled = false;
  #status = "connecting";
  readonly #main: HTMLElement;
  readonly #header: HTMLElement;
  readonly #statusSlot = h("span", { class: "status" });
  readonly #where = h("span", { class: "where" });
  readonly #toggles = h("div", { class: "toggles", role: "toolbar", "aria-label": "View" });
  readonly commandBar: CommandBar;
  readonly #footer: HTMLElement;
  readonly #announce: HTMLElement;
  readonly filter: HTMLInputElement;

  constructor(root: HTMLElement, transport: Transport) {
    this.root = root;
    this.rpc = new Rpc(transport);
    this.filter = h("input", {
      type: "search",
      class: "filter",
      placeholder: "Filter context  ( / )",
      "aria-label":
        "Filter the context: words match names or types, :word types only, =name exactly",
      spellcheck: "false",
    });
    this.filter.addEventListener("input", () => {
      this.query = this.filter.value;
      this.render();
    });
    this.#header = h(
      "header",
      { class: "bar" },
      this.#statusSlot,
      this.#where,
      this.filter,
      this.#toggles,
    );
    this.commandBar = new CommandBar((command, expression) => void this.run(command, expression));
    this.#main = h("main", { class: "panels", tabindex: -1 });
    this.#footer = h("footer", { class: "timeline", "aria-label": "Proof state timeline" });
    this.#announce = h("div", { class: "visually-hidden", "aria-live": "polite" });
    root.classList.add("ag2o-infoview");
    root.replaceChildren(
      this.#header,
      this.#main,
      this.commandBar.element,
      this.#footer,
      this.#announce,
    );
    installNames(this.#main, this.root, () => ({
      reveal: (location) => this.reveal(location),
      explore: this.capabilities?.explore
        ? (term, action) => this.explore(term, action)
        : undefined,
      signature: (location) => this.signature(location),
    }));
    installKeys(this);
    this.rpc.on("infoview/cursor", (params) => this.follow(params as Cursor));
    this.rpc.on("infoview/theme", (params) => this.theme((params as { kind: Theme }).kind));
    this.rpc.on("infoview/capabilities", (params) => {
      this.capabilities = (params as { capabilities: Capabilities | null }).capabilities;
      this.schedule();
    });
    this.rpc.on("ag2o/didCheck", (params) => {
      const { uri } = params as { uri: string };
      if (uri === this.#goalsCache.uri) this.#goalsCache.version = Number.NaN;
      if (uri === this.cursor?.uri) this.schedule();
    });
    this.rpc.on("textDocument/publishDiagnostics", (params) => {
      const { uri, diagnostics } = params as { uri: string; diagnostics: Diagnostic[] };
      this.#published.delete(uri);
      this.#published.set(uri, diagnostics);
      if (this.#published.size > 64) this.#published.delete(this.#published.keys().next().value!);
      // Editors outside the extension get no ag2o/didCheck; a publication
      // marks a checked version just the same.
      if (uri !== this.cursor?.uri) return;
      if (uri === this.#goalsCache.uri) this.#goalsCache.version = Number.NaN;
      this.schedule();
    });
    this.rpc.onReconnect(() => void this.connect());
    this.render();
    void this.connect();
  }

  get commands(): ReadonlySet<string> {
    return new Set(this.capabilities?.commands ?? []);
  }

  async connect() {
    this.#status = "connecting";
    this.render();
    try {
      const connection = await this.rpc.request<Connection>("infoview/connect", {
        client: "ag2o-infoview",
      });
      this.connection = connection;
      this.capabilities = connection.capabilities;
      this.#status = connection.capabilities ? "connected" : "waiting for the server";
      if (connection.theme) this.theme(connection.theme);
      if (connection.cursor) this.follow(connection.cursor);
      else this.render();
    } catch (error) {
      this.#status = error instanceof Error ? error.message : String(error);
      this.render();
    }
  }

  theme(kind: Theme) {
    document.documentElement.dataset.theme = kind;
  }

  /** Follow the editor's cursor. */
  follow(cursor: Cursor) {
    if (sameCursor(cursor, this.cursor)) return;
    this.cursor = cursor;
    this.schedule();
  }

  schedule() {
    if (this.#scheduled) return;
    this.#scheduled = true;
    queueMicrotask(() => {
      this.#scheduled = false;
      void this.refresh();
    });
  }

  async refresh() {
    const cursor = this.cursor;
    if (!cursor) return this.render();
    const ticket = ++this.#ticket;
    const snapshot: Snapshot = { cursor };
    try {
      if (this.capabilities?.infoview) {
        const textDocument = { uri: cursor.uri };
        const cached =
          this.#goalsCache.uri === cursor.uri && !Number.isNaN(this.#goalsCache.version);
        const [info, goals] = await Promise.all([
          this.rpc.request<InfoviewResult>("ag2o/infoview", {
            textDocument,
            position: cursor.position,
          }),
          cached ? this.#goalsCache : this.rpc.request<GoalsResult>("ag2o/goals", { textDocument }),
        ]);
        if (ticket !== this.#ticket) return;
        this.#goalsCache = { uri: cursor.uri, ...goals };
        // A reply for an older version than the goal list is stale.
        snapshot.info = info;
        snapshot.goals = goals.version >= info.version ? goals : undefined;
      } else {
        snapshot.published = (this.#published.get(cursor.uri) ?? []).filter(
          (diagnostic) =>
            diagnostic.range.start.line <= cursor.position.line &&
            cursor.position.line <= diagnostic.range.end.line,
        );
      }
    } catch (error) {
      if (ticket !== this.#ticket) return;
      this.#status = error instanceof RpcError ? `${error.message} (${error.code})` : String(error);
    }
    if (ticket !== this.#ticket) return;
    const added = this.timeline.push(snapshot, snapshotKey(snapshot), Date.now());
    if (added) this.results = [];
    if (!added && this.timeline.latest) this.timeline.latest.state.cursor = cursor;
    if (snapshot.info?.goal && this.capabilities?.synthesis) this.#search(snapshot);
    const goal = snapshot.info?.goal;
    if (added && goal && this.viewing === undefined)
      this.#announce.textContent = `Goal ?${goal.id}: ${goal.type.text}`;
    this.render();
  }

  /** Ask the proof search for fills of the snapshot's goal, once per
      version and goal; the server caches the search as well. */
  #search(snapshot: Snapshot) {
    const key = fillsKey(snapshot, snapshot.info!.goal!);
    if (this.#fills.has(key)) return;
    if (this.#fills.size >= 32) this.#fills.clear();
    this.#fills.set(key, { state: "searching" });
    this.rpc
      .request<FillsResult>(
        "ag2o/fills",
        { textDocument: { uri: snapshot.cursor.uri }, position: snapshot.cursor.position },
        60_000,
      )
      .then(
        (result) => this.#fills.set(key, { state: "done", result }),
        (error: unknown) =>
          this.#fills.set(key, {
            state: "failed",
            message: error instanceof Error ? error.message : String(error),
          }),
      )
      .finally(() => this.render());
  }

  /** The goal of an earlier version that the goal of `snapshot` continues:
      one whose range contains its start, or one on the same line. */
  baseline(index: number): Goal | undefined {
    const current = this.timeline.at(index)?.state;
    const goal = current?.info?.goal;
    if (!current || !goal) return undefined;
    let sameLine: Goal | undefined;
    for (let k = index - 1; k >= 0 && k >= index - 64; k--) {
      const earlier = this.timeline.at(k)!.state;
      const before = earlier.info?.goal;
      if (!before || earlier.cursor.uri !== current.cursor.uri) continue;
      if (earlier.info!.version >= current.info!.version) continue;
      if (contains(before.range, goal.range.start) || contains(goal.range, before.range.start))
        return before;
      if (!sameLine && before.range.start.line === goal.range.start.line) sameLine = before;
    }
    return sameLine;
  }

  /** Run an interaction command on the live goal. */
  async run(command: string, expression: string | undefined) {
    const snapshot = this.timeline.latest?.state;
    const goal = snapshot?.info?.goal;
    if (!snapshot || !goal || this.viewing !== undefined) return;
    const label = command.replace(/^ag2o\./, "");
    const argument: Record<string, unknown> = {
      uri: snapshot.cursor.uri,
      version: snapshot.info!.version,
      goal: goal.id,
    };
    if (expression !== undefined) argument.expression = expression;
    if (command === "ag2o.normalize" || command === "ag2o.goalTypeAndContext")
      argument.mode = this.commandBar.mode;
    try {
      const result = await this.rpc.request<{ result?: Display; applied?: boolean }>(
        "workspace/executeCommand",
        { command, arguments: [argument] },
      );
      if (result?.result)
        this.results = [{ label, display: result.result }, ...this.results].slice(0, 20);
      else if (result?.applied === false)
        this.results = [{ label, error: "The editor did not apply the edit." }, ...this.results];
    } catch (error) {
      this.results = [
        { label, error: error instanceof Error ? error.message : String(error) },
        ...this.results,
      ].slice(0, 20);
    }
    this.render();
  }

  reveal(location: Location) {
    this.rpc
      .request("infoview/reveal", { uri: location.uri, range: location.range, takeFocus: true })
      .catch(() => {});
  }

  /** The hover at a definition, once per location and document version. */
  signature(location: Location): Promise<string | undefined> {
    const { uri, range } = location;
    const key = `${uri}:${range.start.line}:${range.start.character}:${this.timeline.latest?.state.info?.version}`;
    let found = this.#signatures.get(key);
    if (!found) {
      if (this.#signatures.size >= 256) this.#signatures.clear();
      found = this.rpc
        .request<{ contents?: unknown } | null>(
          "textDocument/hover",
          { textDocument: { uri }, position: range.start },
          5000,
        )
        .then(
          (hover) => hoverText(hover?.contents),
          () => undefined,
        );
      this.#signatures.set(key, found);
    }
    return found;
  }

  explore(term: string, action: ExploreAction) {
    return this.rpc
      .request<{ display: Display }>("ag2o/explore", { term, action })
      .then((r) => r.display);
  }

  /** Show the timeline state at `index`, or the live state. */
  view(index: number | undefined) {
    const last = this.timeline.length - 1;
    this.viewing = index === undefined || index >= last || index < 0 ? undefined : index;
    this.render();
  }

  render() {
    const shown = this.viewing ?? this.timeline.length - 1;
    const entry = this.timeline.at(shown);
    const snapshot = entry?.state;
    const readOnly = this.viewing !== undefined;
    this.root.classList.toggle("history", readOnly);
    this.root.classList.toggle("tree", this.tree);
    const scrollTop = this.#main.scrollTop;
    const hadFocus = this.#main.contains(document.activeElement);
    this.#renderHeader(snapshot);
    const sections: (HTMLElement | undefined)[] = [];
    if (readOnly)
      sections.push(
        h(
          "div",
          { class: "banner", role: "status" },
          `Viewing state ${shown + 1} of ${this.timeline.length}`,
          snapshot?.info ? ` · version ${snapshot.info.version}` : "",
          button("Back to live", () => this.view(undefined), { key: "l", className: "primary" }),
        ),
      );
    const goal = snapshot?.info?.goal;
    this.goalView = undefined;
    if (goal) {
      this.goalView = renderGoal(
        goal,
        {
          baseline: this.baseline(shown),
          query: this.query,
          showHidden: this.showHidden,
          innermostFirst: this.innermostFirst,
          commands: this.commands,
          readOnly,
        },
        {
          run: (command, expression) => void this.run(command, expression),
          reveal: (g) => this.reveal({ uri: snapshot!.cursor.uri, range: g.range }),
          scroller: this.#main,
        },
      );
      sections.push(this.goalView.element);
      sections.push(
        renderFills(
          this.#fills.get(fillsKey(snapshot!, goal)),
          (fill) => void this.run("ag2o.give", fill.text),
          readOnly,
        ),
      );
      if (!readOnly && this.results.length) sections.push(renderResults(this.results));
    } else if (snapshot?.info) sections.push(h("p", { class: "empty" }, "No goal at the cursor."));
    if (snapshot?.info?.term) sections.push(renderTerm(snapshot.info.term));
    sections.push(
      renderMessages(
        snapshot?.info?.diagnostics ?? snapshot?.published ?? [],
        snapshot?.info?.messages ?? [],
      ),
    );
    if (snapshot?.goals)
      sections.push(
        renderGoalList(snapshot.goals.goals, goal?.id, (g) =>
          this.reveal({ uri: snapshot.cursor.uri, range: g.range }),
        ),
      );
    if (!snapshot) sections.push(this.#placeholder());
    this.commandBar.update(
      goal,
      goal && snapshot
        ? `${snapshot.cursor.uri}:${goal.range.start.line}:${goal.range.start.character}:${goal.contents ?? ""}`
        : "",
      this.commands,
      readOnly,
    );
    this.#main.replaceChildren(...sections.filter((s): s is HTMLElement => s !== undefined));
    this.#main.scrollTop = scrollTop;
    // Keep keyboard focus in the panel when its focused element was replaced.
    if (hadFocus && !this.#main.contains(document.activeElement))
      this.#main.focus({ preventScroll: true });
    this.#renderFooter(shown);
  }

  #placeholder() {
    if (!this.capabilities && this.#status !== "connecting")
      return h(
        "div",
        { class: "empty" },
        h("p", {}, "The language server has not announced the ag2o interaction protocol yet."),
        h("p", {}, "Open an Agda file; goals appear when the server checks it."),
      );
    return h("p", { class: "empty" }, "Move the cursor in an Agda file to see its goal.");
  }

  #renderHeader(snapshot: Snapshot | undefined) {
    const cursor = snapshot?.cursor ?? this.cursor;
    const where = cursor
      ? `${fileName(cursor.uri)}:${lineColumn(cursor.position)}${snapshot?.info ? ` · v${snapshot.info.version}` : ""}`
      : "No cursor yet";
    this.#toggles.replaceChildren(
      button("Tree", () => ((this.tree = !this.tree), this.render()), {
        key: "t",
        pressed: this.tree,
        title: "Lay out terms as trees",
      }),
      button("Hidden", () => ((this.showHidden = !this.showHidden), this.render()), {
        key: "h",
        pressed: this.showHidden,
        title: "Show inaccessible names",
      }),
      button(
        this.innermostFirst ? "Inner ↑" : "Outer ↑",
        () => ((this.innermostFirst = !this.innermostFirst), this.render()),
        { key: "o", title: "Context order" },
      ),
      button("?", () => this.root.querySelector<HTMLDialogElement>("dialog.help")?.showModal(), {
        key: "?",
        title: "Keyboard shortcuts",
      }),
    );
    // The filter stays in place: moving a focused field would lose its
    // selection, undo history and composition.
    const connected = this.#status === "connected";
    this.#statusSlot.className = `status ${connected ? "ok" : "warn"}`;
    this.#statusSlot.title = this.#status;
    this.#statusSlot.textContent = connected ? "●" : "○";
    this.#where.textContent = where;
  }

  #renderFooter(shown: number) {
    const count = this.timeline.length;
    if (count === 0) return this.#footer.replaceChildren();
    const slider = h("input", {
      type: "range",
      min: 0,
      max: Math.max(0, count - 1),
      value: shown,
      "aria-label": "Timeline position",
      "aria-valuetext": `State ${shown + 1} of ${count}`,
    });
    slider.addEventListener("input", () => this.view(Number(slider.value)));
    const pinned = this.timeline.at(shown)?.pinned ?? false;
    this.#footer.replaceChildren(
      button("◀", () => this.view(shown - 1), { key: "[", title: "Previous state" }),
      slider,
      button("▶", () => this.view(shown + 1), { key: "]", title: "Next state" }),
      button(pinned ? "Unpin" : "Pin", () => (this.timeline.toggle(shown), this.render()), {
        key: "p",
        pressed: pinned,
      }),
      button("Live", () => this.view(undefined), { key: "l", pressed: this.viewing === undefined }),
      sparkline(this.timeline, shown, (index) => this.view(index)),
    );
  }
}

const renderResults = (results: Infoview["results"]) =>
  h(
    "section",
    { class: "results", "aria-label": "Command results" },
    h("h3", {}, "Results"),
    ...results.map((result) =>
      h(
        "div",
        { class: result.error ? "result error" : "result" },
        h("span", { class: "label" }, result.label),
        result.display ? renderDisplay(result.display) : h("span", {}, result.error ?? ""),
      ),
    ),
  );
