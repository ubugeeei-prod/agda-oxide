// How the infoview reaches its host: a VS Code webview's message port, the
// language server's loopback bridge, or an object a page installs. Every
// host carries JSON-RPC 2.0 messages; README.md specifies them.

import type { Message } from "./protocol";

export type Transport = {
  readonly name: string;
  send(message: Message): void;
  /** Called with every message from the host, and with `undefined` when the
      connection is lost and later restored, so the view can reconnect. */
  listen(handler: (message: Message | undefined) => void): void;
};

/** A host a page installs as `globalThis.ag2oInfoviewHost` before the
    infoview script runs, such as the demo or an embedding editor. */
export type EmbeddedHost = {
  name?: string;
  send(message: Message): void;
  onMessage(handler: (message: Message) => void): void;
};

const isMessage = (value: unknown): value is Message =>
  typeof value === "object" && value !== null && (value as { jsonrpc?: unknown }).jsonrpc === "2.0";

const embedded = (host: EmbeddedHost): Transport => ({
  name: host.name ?? "embedded",
  send: (message) => host.send(message),
  listen: (handler) => host.onMessage((message) => isMessage(message) && handler(message)),
});

type VsCodeApi = { postMessage(message: unknown): void };

const vscode = (api: VsCodeApi): Transport => ({
  name: "vscode",
  send: (message) => api.postMessage(message),
  listen: (handler) =>
    globalThis.addEventListener("message", (event: MessageEvent) => {
      if (isMessage(event.data)) handler(event.data);
    }),
});

/** The bridge `ag2o lsp` serves on 127.0.0.1: server events arrive on
    `events`, an event stream, and the page posts its messages to `rpc`.
    The token from the page's fragment authorizes both. */
export const bridge = (token: string, base = ""): Transport => {
  let client: string | undefined;
  let queue: Message[] = [];
  let handler: (message: Message | undefined) => void = () => {};
  const post = (message: Message) =>
    void fetch(`${base}rpc`, {
      method: "POST",
      headers: {
        authorization: `Bearer ${token}`,
        "content-type": "application/json",
        "x-ag2o-client": client ?? "",
      },
      body: JSON.stringify(message),
      cache: "no-store",
    }).catch(() => {});
  const connect = () => {
    const events = new EventSource(`${base}events?token=${encodeURIComponent(token)}`);
    events.onmessage = (event) => {
      let message: unknown;
      try {
        message = JSON.parse(event.data);
      } catch {
        return;
      }
      if (!isMessage(message)) return;
      if ("method" in message && message.method === "infoview/hello") {
        const reconnected = client !== undefined;
        const id = (message.params as { client?: unknown } | undefined)?.client;
        client = typeof id === "string" ? id : "";
        const pending = queue;
        queue = [];
        pending.forEach(post);
        if (reconnected) handler(undefined);
        return;
      }
      handler(message);
    };
    // The browser reconnects on its own after a dropped stream.
    events.onerror = () => {
      if (events.readyState === EventSource.CLOSED) setTimeout(connect, 1000);
    };
  };
  connect();
  return {
    name: "ag2o",
    send: (message) => (client === undefined ? queue.push(message) : post(message)),
    listen: (listener) => {
      handler = listener;
    },
  };
};

/** The bridge token in a fragment such as `#token=…`, kept for reloads of
    the same tab. */
export const bridgeToken = (): string | undefined => {
  const fromHash = new URLSearchParams(location.hash.slice(1)).get("token");
  try {
    if (fromHash) sessionStorage.setItem("ag2o-infoview-token", fromHash);
    return fromHash ?? sessionStorage.getItem("ag2o-infoview-token") ?? undefined;
  } catch {
    return fromHash ?? undefined;
  }
};

/** The host this page runs in, or `undefined` when there is none. */
export const detect = (): Transport | undefined => {
  const scope = globalThis as unknown as {
    ag2oInfoviewHost?: EmbeddedHost;
    acquireVsCodeApi?: () => VsCodeApi;
  };
  if (scope.ag2oInfoviewHost) return embedded(scope.ag2oInfoviewHost);
  if (typeof scope.acquireVsCodeApi === "function") return vscode(scope.acquireVsCodeApi());
  const token = bridgeToken();
  if (token && location.protocol === "http:") return bridge(token);
  return undefined;
};

type Pending = { resolve(value: unknown): void; reject(error: Error): void; timer: number };

export class RpcError extends Error {
  constructor(
    readonly code: number,
    message: string,
  ) {
    super(message);
  }
}

/** Requests with replies, and notifications by method, over a transport. */
export class Rpc {
  #next = 1;
  #pending = new Map<string, Pending>();
  #handlers = new Map<string, (params: unknown) => void>();
  #reconnect: () => void = () => {};

  constructor(readonly transport: Transport) {
    transport.listen((message) => (message ? this.#receive(message) : this.#reconnected()));
  }

  request<T>(method: string, params: unknown, timeout = 30_000): Promise<T> {
    const id = this.#next++;
    return new Promise<T>((resolve, reject) => {
      const timer = setTimeout(() => {
        this.#pending.delete(String(id));
        reject(new RpcError(-32800, `${method} timed out`));
      }, timeout) as unknown as number;
      this.#pending.set(String(id), {
        resolve: resolve as (value: unknown) => void,
        reject,
        timer,
      });
      this.transport.send({ jsonrpc: "2.0", id, method, params });
    });
  }

  notify(method: string, params: unknown) {
    this.transport.send({ jsonrpc: "2.0", method, params });
  }

  on(method: string, handler: (params: unknown) => void) {
    this.#handlers.set(method, handler);
  }

  onReconnect(handler: () => void) {
    this.#reconnect = handler;
  }

  #reconnected() {
    for (const [, pending] of this.#pending) {
      clearTimeout(pending.timer);
      pending.reject(new RpcError(-32099, "connection restarted"));
    }
    this.#pending.clear();
    this.#reconnect();
  }

  #receive(message: Message) {
    if ("method" in message) {
      this.#handlers.get(message.method)?.(message.params);
      return;
    }
    if (!("id" in message) || message.id === null) return;
    const pending = this.#pending.get(String(message.id));
    if (!pending) return;
    this.#pending.delete(String(message.id));
    clearTimeout(pending.timer);
    if ("error" in message && message.error)
      pending.reject(new RpcError(message.error.code, message.error.message));
    else pending.resolve("result" in message ? message.result : null);
  }
}
