// The connection to `ag2o lsp`: starting, restarting, and the typed ag2o
// requests. Everything else in the extension talks to the server through
// `Session`, which also says what the running server supports.

import * as path from "node:path";
import * as vscode from "vscode";
import {
  LanguageClient,
  RevealOutputChannelOn,
  State,
  type LanguageClientOptions,
} from "vscode-languageclient/node";
import {
  clientExperimental,
  methods,
  noFeatures,
  parseFeatures,
  type Abbreviations,
  type CommandArguments,
  type DidCheck,
  type Features,
  type GoalsResult,
  type InfoviewResult,
  type Position,
} from "./protocol";
import { initializationOptions, serverArguments } from "./settings";
import { quietCodeLens, quietDiagnostic, startFailure, trustedCommands } from "./server_view";

export type SessionState = "stopped" | "starting" | "running";

export type PublishedDiagnostics = { uri: string; diagnostics: unknown[] };

export class Session implements vscode.Disposable {
  private client: LanguageClient | undefined;
  private starting: Promise<void> | undefined;
  private features: Features = noFeatures;
  private readonly stateEmitter = new vscode.EventEmitter<SessionState>();
  private readonly checkEmitter = new vscode.EventEmitter<DidCheck>();
  private readonly diagnosticsEmitter = new vscode.EventEmitter<PublishedDiagnostics>();
  private readonly subscriptions: vscode.Disposable[] = [];
  readonly output: vscode.LogOutputChannel;
  readonly trace: vscode.LogOutputChannel;

  /** Fires when the server starts, stops or restarts. */
  readonly onDidChangeState = this.stateEmitter.event;
  /** Fires on `ag2o/didCheck`. */
  readonly onDidCheck = this.checkEmitter.event;
  /** Fires on `textDocument/publishDiagnostics`, in protocol form. */
  readonly onDidPublishDiagnostics = this.diagnosticsEmitter.event;

  constructor() {
    this.output = vscode.window.createOutputChannel("Agda Oxide", { log: true });
    this.trace = vscode.window.createOutputChannel("Agda Oxide Trace", { log: true });
  }

  get state(): SessionState {
    if (this.client === undefined) return "stopped";
    return this.client.state === State.Running ? "running" : "starting";
  }

  get supported(): Features {
    // The first ag2o/didCheck can arrive before start() resolves, so read
    // the capabilities as soon as the client has them.
    const capabilities = this.client?.initializeResult?.capabilities;
    if (this.features === noFeatures && capabilities !== undefined) {
      this.features = parseFeatures(capabilities);
    }
    return this.features;
  }

  /** Starts the server unless it is already running. */
  start(): Promise<void> {
    if (this.client !== undefined) return this.starting ?? Promise.resolve();
    const folder = vscode.workspace.workspaceFolders?.[0]?.uri.fsPath;
    const { command, args, cwd } = serverArguments(
      vscode.workspace.getConfiguration("ag2o"),
      folder,
    );
    this.output.info(`Starting ${command} ${args.join(" ")}`);
    const options = { command, args, options: { cwd } };
    const client = new LanguageClient(
      "ag2o",
      "Agda Oxide",
      { run: options, debug: options },
      this.clientOptions(),
    );
    // The server sends ag2o/didCheck only to clients that declare the extension.
    client.registerFeature({
      fillClientCapabilities: (capabilities) => {
        capabilities.experimental = { ...capabilities.experimental, ...clientExperimental };
      },
      initialize: () => undefined,
      getState: () => ({ kind: "static" }),
      clear: () => undefined,
    });
    this.client = client;
    this.subscriptions.push(
      client.onDidChangeState(() => this.stateEmitter.fire(this.state)),
      client.onNotification(methods.didCheck, (params: DidCheck) => this.checkEmitter.fire(params)),
    );
    this.stateEmitter.fire("starting");
    this.starting = client.start().then(
      () => this.started(client),
      (error: unknown) => this.failed(command, error),
    );
    return this.starting;
  }

  private clientOptions(): LanguageClientOptions {
    return {
      documentSelector: [
        { scheme: "file", language: "agda" },
        { scheme: "untitled", language: "agda" },
      ],
      initializationOptions: initializationOptions(vscode.workspace.getConfiguration("ag2o")),
      outputChannel: this.output,
      traceOutputChannel: this.trace,
      revealOutputChannelOn: RevealOutputChannelOn.Never,
      synchronize: { configurationSection: "ag2o" },
      middleware: {
        // Goals are drawn by the extension; a lens per declaration that
        // checks and a squiggle per goal would repeat them.
        provideCodeLenses: async (document, token, next) =>
          (await next(document, token))?.filter((lens) => !quietCodeLens(lens.command?.title)),
        // Hovers render as Markdown with Agda code blocks, which the
        // grammar highlights; links may run ag2o's own commands only.
        provideHover: async (document, position, token, next) => {
          const hover = await next(document, position, token);
          for (const content of hover?.contents ?? []) {
            if (content instanceof vscode.MarkdownString) {
              content.isTrusted = { enabledCommands: trustedCommands };
              content.supportThemeIcons = true;
            }
          }
          return hover;
        },
        handleDiagnostics: (uri, published, next) => this.publish(uri, published, next),
      },
      initializationFailedHandler: (error) => {
        this.output.error(`The server failed to initialize: ${String(error)}`);
        return false;
      },
    };
  }

  /** Shows the diagnostics, those of goals as hints, and reports them. */
  private publish(
    uri: vscode.Uri,
    diagnostics: vscode.Diagnostic[],
    show: (uri: vscode.Uri, diagnostics: vscode.Diagnostic[]) => void,
  ): void {
    for (const diagnostic of diagnostics) {
      if (quietDiagnostic(diagnostic.message)) {
        diagnostic.severity = vscode.DiagnosticSeverity.Hint;
      }
    }
    show(uri, diagnostics);
    const converter = this.client?.code2ProtocolConverter;
    if (converter === undefined) return;
    this.diagnosticsEmitter.fire({
      uri: uri.toString(),
      diagnostics: diagnostics.map((diagnostic) => converter.asDiagnostic(diagnostic)),
    });
  }

  private started(client: LanguageClient): void {
    this.features = parseFeatures(client.initializeResult?.capabilities);
    const { version } = this.features;
    const ag2o = version === 0 ? "without ag2o extensions" : `ag2o protocol ${version}`;
    this.output.info(`Server running (${ag2o}).`);
    this.stateEmitter.fire(this.state);
  }

  private failed(command: string, error: unknown): void {
    const message = error instanceof Error ? error.message : String(error);
    this.output.error(`Could not start ${command}: ${message}`);
    const failure = startFailure(command, message);
    void vscode.window
      .showErrorMessage(failure.message, ...failure.actions)
      .then((choice) => this.recover(choice, command));
    this.client = undefined;
    this.features = noFeatures;
    this.stateEmitter.fire("stopped");
  }

  /** Runs the reader's choice after a failed start. */
  private recover(choice: string | undefined, command: string): void {
    switch (choice) {
      case "Set path…":
        void vscode.commands.executeCommand("workbench.action.openSettings", "ag2o.server.path");
        return;
      case "How to install":
        void vscode.env.openExternal(
          vscode.Uri.parse("https://github.com/ubugeeei-prod/agda-oxide#readme"),
        );
        return;
      case "Run doctor": {
        const terminal = vscode.window.createTerminal("ag2o doctor");
        terminal.show();
        terminal.sendText(`${JSON.stringify(command)} editor doctor`);
        return;
      }
      case "Show output":
        this.output.show();
        return;
      case "Retry":
        void this.start();
    }
  }

  async stop(): Promise<void> {
    const client = this.client;
    this.client = undefined;
    this.starting = undefined;
    this.features = noFeatures;
    for (const subscription of this.subscriptions.splice(0)) subscription.dispose();
    if (client !== undefined) {
      try {
        await client.stop(2000);
      } catch (error) {
        this.output.warn(`Stopping the server: ${String(error)}`);
      }
    }
    this.stateEmitter.fire("stopped");
  }

  async restart(): Promise<void> {
    await this.stop();
    await this.start();
  }

  private running(): LanguageClient | undefined {
    return this.client?.state === State.Running ? this.client : undefined;
  }

  async goals(uri: vscode.Uri, token?: vscode.CancellationToken): Promise<GoalsResult | undefined> {
    const client = this.running();
    if (client === undefined || !this.supported.infoview) return undefined;
    return send<GoalsResult>(
      client,
      methods.goals,
      { textDocument: { uri: uri.toString() } },
      token,
    );
  }

  async infoview(
    uri: vscode.Uri,
    position: Position,
    token?: vscode.CancellationToken,
  ): Promise<InfoviewResult | undefined> {
    const client = this.running();
    if (client === undefined || !this.supported.infoview) return undefined;
    const params = { textDocument: { uri: uri.toString() }, position };
    return send<InfoviewResult>(client, methods.infoview, params, token);
  }

  async abbreviations(): Promise<Abbreviations | undefined> {
    const client = this.running();
    if (client === undefined || !this.supported.flags.has("abbreviations")) return undefined;
    return client.sendRequest<Abbreviations>(methods.abbreviations, {});
  }

  /** The server's `capabilities.experimental.ag2o` as sent, or null. */
  get rawCapabilities(): unknown {
    const experimental = this.client?.initializeResult?.capabilities.experimental as
      | { ag2o?: unknown }
      | undefined;
    return this.supported.version === 0 ? null : (experimental?.ag2o ?? null);
  }

  /** Relays a request the infoview sent, unchanged. */
  async relay(method: string, params: object): Promise<unknown> {
    const client = this.running();
    if (client === undefined) throw new Error("The Agda language server is not running.");
    return send<unknown>(client, method, params, undefined);
  }

  /** A custom request the server advertised as an `experimental.ag2o` flag. */
  async request<R>(
    flag: string,
    method: string,
    params: object,
    token?: vscode.CancellationToken,
  ): Promise<R | undefined> {
    const client = this.running();
    if (client === undefined || !this.supported.flags.has(flag)) return undefined;
    return send<R>(client, method, params, token);
  }

  async execute<R>(command: string, args: CommandArguments): Promise<R> {
    const client = this.running();
    if (client === undefined) throw new Error("The Agda language server is not running.");
    return client.sendRequest<R>("workspace/executeCommand", { command, arguments: [args] });
  }

  async virtualDocument(uri: vscode.Uri): Promise<string | undefined> {
    const client = this.running();
    if (client === undefined) return undefined;
    const reply = await client.sendRequest<{ text?: unknown }>("agx/virtualDocument", {
      uri: uri.toString(),
    });
    return typeof reply?.text === "string" ? reply.text : undefined;
  }

  dispose(): void {
    void this.stop();
    this.stateEmitter.dispose();
    this.checkEmitter.dispose();
    this.diagnosticsEmitter.dispose();
    this.output.dispose();
    this.trace.dispose();
  }
}

/**
 * Sends a request with one params object. vscode-jsonrpc collects every
 * argument after the method into the params, so an undefined token would
 * turn them into the array `[params, null]`; pass the token only when set.
 */
function send<R>(
  client: LanguageClient,
  method: string,
  params: object,
  token: vscode.CancellationToken | undefined,
): Promise<R> {
  return token === undefined
    ? client.sendRequest<R>(method, params)
    : client.sendRequest<R>(method, params, token);
}

/** The extension's own resources, such as the bundled abbreviations. */
export function resource(context: vscode.ExtensionContext, ...parts: string[]): vscode.Uri {
  return vscode.Uri.file(path.join(context.extensionPath, ...parts));
}
