// A headless LSP client for the integration test: Content-Length framing
// over a child process's standard streams, requests with ids, and handlers
// for the server's requests and notifications. It answers
// `workspace/applyEdit` by applying the edit to its copy of the document, as
// an editor would.

import { spawn, type ChildProcessWithoutNullStreams } from "node:child_process";

type Message = {
  jsonrpc: "2.0";
  id?: number | string;
  method?: string;
  params?: unknown;
  result?: unknown;
  error?: { code: number; message: string };
};

export class LspProcess {
  private readonly child: ChildProcessWithoutNullStreams;
  private buffer = Buffer.alloc(0);
  private nextId = 1;
  private readonly pending = new Map<
    number,
    { resolve: (value: unknown) => void; reject: (error: Error) => void }
  >();
  private readonly waiters: {
    method: string;
    test: (params: unknown) => boolean;
    resolve: (params: unknown) => void;
  }[] = [];
  readonly notifications: { method: string; params: unknown }[] = [];
  readonly stderr: string[] = [];
  /** Answers server requests by method. */
  readonly handlers = new Map<string, (params: unknown) => unknown>();

  constructor(command: string, args: string[], cwd?: string) {
    this.child = spawn(command, args, { cwd, stdio: ["pipe", "pipe", "pipe"] });
    this.child.stdout.on("data", (chunk: Buffer) => this.receive(chunk));
    this.child.stderr.on("data", (chunk: Buffer) => this.stderr.push(chunk.toString()));
    this.child.on("exit", (code) => {
      for (const { reject } of this.pending.values())
        reject(new Error(`server exited with ${code}`));
      this.pending.clear();
    });
  }

  private send(message: Message): void {
    const body = Buffer.from(JSON.stringify(message), "utf8");
    this.child.stdin.write(
      Buffer.concat([Buffer.from(`Content-Length: ${body.length}\r\n\r\n`), body]),
    );
  }

  private receive(chunk: Buffer): void {
    this.buffer = Buffer.concat([this.buffer, chunk]);
    for (;;) {
      const headerEnd = this.buffer.indexOf("\r\n\r\n");
      if (headerEnd < 0) return;
      const header = this.buffer.toString("ascii", 0, headerEnd);
      const length = Number(/Content-Length: *(\d+)/i.exec(header)?.[1]);
      if (!Number.isFinite(length)) throw new Error(`bad header ${header}`);
      const start = headerEnd + 4;
      if (this.buffer.length < start + length) return;
      const message = JSON.parse(this.buffer.toString("utf8", start, start + length)) as Message;
      this.buffer = this.buffer.subarray(start + length);
      this.dispatch(message);
    }
  }

  private dispatch(message: Message): void {
    if (message.method === undefined) {
      const waiting = this.pending.get(message.id as number);
      if (waiting === undefined) return;
      this.pending.delete(message.id as number);
      if (message.error !== undefined) {
        waiting.reject(
          Object.assign(new Error(message.error.message), { code: message.error.code }),
        );
      } else {
        waiting.resolve(message.result);
      }
      return;
    }
    if (message.id !== undefined) {
      const handler = this.handlers.get(message.method);
      if (handler === undefined) {
        this.send({ jsonrpc: "2.0", id: message.id, result: null });
      } else {
        this.send({ jsonrpc: "2.0", id: message.id, result: handler(message.params) });
      }
      return;
    }
    this.notifications.push({ method: message.method, params: message.params });
    for (let i = this.waiters.length - 1; i >= 0; i--) {
      const waiter = this.waiters[i];
      if (waiter.method === message.method && waiter.test(message.params)) {
        this.waiters.splice(i, 1);
        waiter.resolve(message.params);
      }
    }
  }

  request<R>(method: string, params: unknown): Promise<R> {
    const id = this.nextId++;
    return new Promise<R>((resolve, reject) => {
      this.pending.set(id, { resolve: resolve as (value: unknown) => void, reject });
      this.send({ jsonrpc: "2.0", id, method, params });
    });
  }

  notify(method: string, params: unknown): void {
    this.send({ jsonrpc: "2.0", method, params });
  }

  /** The first notification of `method` passing `test`, past or future. */
  waitFor<P>(method: string, test: (params: P) => boolean, timeoutMs = 30_000): Promise<P> {
    const seen = this.notifications.find(
      (entry) => entry.method === method && test(entry.params as P),
    );
    if (seen !== undefined) return Promise.resolve(seen.params as P);
    return new Promise<P>((resolve, reject) => {
      const timer = setTimeout(
        () => reject(new Error(`no ${method} within ${timeoutMs} ms`)),
        timeoutMs,
      );
      this.waiters.push({
        method,
        test: test as (params: unknown) => boolean,
        resolve: (params) => {
          clearTimeout(timer);
          resolve(params as P);
        },
      });
    });
  }

  async close(): Promise<number | null> {
    try {
      await Promise.race([
        this.request("shutdown", undefined),
        new Promise((_, reject) =>
          setTimeout(() => reject(new Error("shutdown timed out")), 5000).unref(),
        ),
      ]);
      this.notify("exit", undefined);
    } catch {
      // The process may already be gone.
    }
    return new Promise((resolve) => {
      if (this.child.exitCode !== null) resolve(this.child.exitCode);
      else this.child.on("exit", (code) => resolve(code));
      setTimeout(() => this.child.kill(), 5000).unref();
    });
  }
}

type TextEdit = {
  range: { start: { line: number; character: number }; end: { line: number; character: number } };
  newText: string;
};

/** Applies LSP text edits to `text`, last edit first. */
export function applyEdits(text: string, edits: readonly TextEdit[]): string {
  const lineStarts = [0];
  for (let i = 0; i < text.length; i++) if (text.charCodeAt(i) === 10) lineStarts.push(i + 1);
  const offset = (position: { line: number; character: number }) =>
    Math.min(text.length, (lineStarts[position.line] ?? text.length) + position.character);
  const sorted = [...edits].sort((a, b) => offset(b.range.start) - offset(a.range.start));
  let result = text;
  for (const edit of sorted) {
    result =
      result.slice(0, offset(edit.range.start)) +
      edit.newText +
      result.slice(offset(edit.range.end));
  }
  return result;
}
