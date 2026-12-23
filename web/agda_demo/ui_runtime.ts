// The runtime of `ui.core` components compiled by ag2o build --target js.
//
// A component is a setup program that ends in a view. The runtime runs the
// setup (creating cells), mounts the view once, binds every signal to the
// node or attribute it shows, and delegates events from the root to the
// handlers each element declares: a handler receives the event's payload
// (nothing for a click, the input's value for input, the key for keydown)
// and its action runs as one batch, after which only the bindings that read
// a changed cell or a settled task rerun. There is no virtual DOM.
//
// An asynchronous signal runs its task when its input changes. Until the
// task of the latest generation settles, the signal is pending, and so is
// everything computed from it; a stale task's result is dropped. A binding
// that reads a pending value keeps its node as it was and makes its nearest
// Suspense boundary show the fallback; a failed value does the same for the
// nearest error boundary.
//
// Values arrive in the backend's representation: constructors are
// `{ tag, f0, … }`, and implicit index arguments such as availabilities are
// retained fields. The runtime therefore reads each constructor's payload
// from its last fields, which stay put when an index is erased.

type Data = { readonly tag: number; readonly [field: string]: unknown };

// The name functions take the value last; any arguments before it are
// implicit arguments the backend kept, which the runtime passes as unknown.
export interface Names {
  tag: (...args: never[]) => string;
  attribute: (...args: never[]) => string;
  event: (...args: never[]) => string;
}

const named = (f: (...args: never[]) => string, value: unknown): string =>
  (f as (...args: unknown[]) => string)(
    ...Array.from({ length: Math.max(0, f.length - 1) }, () => undefined),
    value,
  );

// What the host lends the runtime for tasks: effects stay at the root.
export interface Host {
  fetchText(url: string): Promise<string>;
}

const size = (d: Data) => Object.keys(d).length - 1;
const last = (d: Data, n: number) => d["f" + (size(d) - n)];

interface Cell {
  value: unknown;
  readonly readers: Set<Binding>;
}
interface Binding {
  run(): void;
  cells: Set<Cell>;
}

// The state of an asynchronous signal: the latest input, its generation,
// and how its task ended.
interface Async {
  input: unknown;
  generation: number;
  state: { pending: true } | { pending: false; failed: boolean; value: unknown };
  readonly readers: Set<Binding>;
}

const PENDING = Symbol("pending");
class Failure {
  readonly message: string;
  constructor(message: string) {
    this.message = message;
  }
}

function* items(list: unknown): Generator<unknown> {
  for (let cell = list as Data; cell.tag === 1; cell = cell.f1 as Data) yield cell.f0;
}

function* consItems(list: unknown): Generator<unknown> {
  for (let cell = list as Data; cell.tag === 1; cell = last(cell, 1) as Data) yield last(cell, 2);
}

const apply = (f: unknown, ...args: unknown[]) =>
  args.reduce((g, a) => (g as (x: unknown) => unknown)(a), f);

// A task is `∀ {R} → Prog R task A`: apply it to the erased cell type.
const program = (task: unknown): Data =>
  (typeof task === "function" ? apply(task, undefined) : task) as Data;

interface Boundary {
  readonly waiting: Set<Binding>;
  readonly failing: Set<Binding>;
  update(): void;
}

// Run a task program to a promise of its result.
async function perform(task: Data, host: Host): Promise<unknown> {
  let p = task;
  while (p.tag === 1) {
    const op = p.f0 as Data;
    let result: unknown;
    switch (op.tag) {
      case 8:
        throw new Failure(last(op, 1) as string);
      case 9:
        result = await host.fetchText(op.f0 as string);
        break;
      case 11:
        await new Promise((done) => setTimeout(done, Number(op.f0)));
        break;
      default:
        throw new Failure("this task is not supported yet");
    }
    p = apply(p.f1, result) as Data;
  }
  return p.f0;
}

// Run a component's setup, creating its cells, and return its view.
function setup(component: unknown): unknown {
  let p = component as Data;
  while (p.tag === 1) {
    const op = p.f0 as Data;
    if (op.tag !== 0) throw new Error("ui runtime: only cells are supported in setup");
    const cell: Cell = { value: op.f0, readers: new Set() };
    p = apply(p.f1, cell) as Data;
  }
  return p.f0;
}

// Payloads by event name.
function payload(name: string, e: Event): unknown {
  switch (name) {
    case "input":
      return (e.target as HTMLInputElement).value;
    case "keydown":
      return (e as KeyboardEvent).key;
    default:
      return undefined;
  }
}

function showAttribute(el: Element, attribute: string, value: unknown): void {
  // An input's value is its live property, not its default.
  if (attribute === "value" && el instanceof HTMLInputElement) {
    if (typeof value === "string" && el.value !== value) el.value = value;
  } else if (value === false || value === null || value === undefined) {
    el.removeAttribute(attribute);
  } else if (typeof value === "string") el.setAttribute(attribute, value);
  // A natural is a number, or a bigint beyond 2⁵³ − 1.
  else if (typeof value === "number" || typeof value === "bigint") {
    el.setAttribute(attribute, String(value));
  } else el.setAttribute(attribute, "");
}

export function mount(root: Element, component: unknown, names: Names, host: Host): void {
  const pending = new Set<Binding>();
  const handlers = new WeakMap<EventTarget, Map<string, (payload: unknown) => unknown>>();
  const listening = new Set<string>();
  const asyncs = new WeakMap<object, Async>();
  let suspense: Boundary | null = null;
  let errors: Boundary | null = null;

  const rerun = (readers: Set<Binding>) => {
    readers.forEach((b) => pending.add(b));
  };
  const flush = () => {
    const batch = [...pending];
    pending.clear();
    batch.forEach((b) => b.run());
  };

  // The current value of a signal, recording what it reads; PENDING or a
  // Failure when an asynchronous input has not succeeded.
  const read = (signal: unknown, binding: Binding): unknown => {
    const s = signal as Data;
    switch (s.tag) {
      case 0: {
        const cell = s.f0 as Cell;
        binding.cells.add(cell);
        return cell.value;
      }
      case 1:
        return s.f0;
      case 2: {
        const a = read(last(s, 1), binding);
        return a === PENDING || a instanceof Failure ? a : apply(last(s, 2), a);
      }
      case 3: {
        const a = read(last(s, 2), binding);
        const b = read(last(s, 1), binding);
        for (const x of [a, b]) if (x === PENDING || x instanceof Failure) return x;
        return apply(last(s, 3), a, b);
      }
      case 4: {
        const input = read(last(s, 2), binding);
        if (input === PENDING || input instanceof Failure) return input;
        let node = asyncs.get(s);
        if (!node) {
          node = { input: PENDING, generation: 0, state: { pending: true }, readers: new Set() };
          asyncs.set(s, node);
        }
        node.readers.add(binding);
        if (!Object.is(node.input, input)) {
          const generation = ++node.generation;
          const current = node;
          current.input = input;
          current.state = { pending: true };
          perform(program(apply(last(s, 1), input)), host).then(
            (value) => settle(current, generation, false, value),
            (error: unknown) => settle(current, generation, true, error),
          );
        }
        const state = node.state;
        if (state.pending) return PENDING;
        return state.failed ? new Failure(String(state.value)) : state.value;
      }
      default:
        throw new Error("ui runtime: this signal is not supported yet");
    }
  };

  // Only the latest generation commits; a stale result is dropped.
  const settle = (node: Async, generation: number, failed: boolean, value: unknown) => {
    if (generation !== node.generation) return;
    node.state = { pending: false, failed, value };
    rerun(node.readers);
    flush();
  };

  const bind = (show: (value: unknown) => void, signal: unknown) => {
    const waitingIn = suspense;
    const failingIn = errors;
    const binding: Binding = {
      cells: new Set(),
      run() {
        for (const cell of binding.cells) cell.readers.delete(binding);
        binding.cells = new Set();
        const value = read(signal, binding);
        for (const cell of binding.cells) cell.readers.add(binding);
        const wait = value === PENDING;
        const fail = value instanceof Failure;
        if (waitingIn) {
          if (wait) waitingIn.waiting.add(binding);
          else waitingIn.waiting.delete(binding);
          waitingIn.update();
        }
        if (failingIn) {
          if (fail) failingIn.failing.add(binding);
          else failingIn.failing.delete(binding);
          failingIn.update();
        }
        if (!wait && !fail) show(value);
      },
    };
    binding.run();
  };

  // Run an action program; the bindings of changed cells rerun once at the
  // end, as one batch.
  const act = (action: unknown) => {
    let p = action as Data;
    while (p.tag === 1) {
      const op = p.f0 as Data;
      let result: unknown;
      switch (op.tag) {
        case 3: {
          const cell = op.f0 as Cell;
          cell.value = op.f1;
          rerun(cell.readers);
          break;
        }
        case 4: {
          const cell = op.f0 as Cell;
          cell.value = apply(op.f1, cell.value);
          rerun(cell.readers);
          break;
        }
        case 5:
          result = read(last(op, 1), { cells: new Set(), run() {} });
          break;
        default:
          throw new Error("ui runtime: this action is not supported yet");
      }
      p = apply(p.f1, result) as Data;
    }
    flush();
  };

  const listen = (name: string) => {
    if (listening.has(name)) return;
    listening.add(name);
    root.addEventListener(name, (e) => {
      for (
        let node = e.target as Node | null;
        node && node !== root.parentNode;
        node = node.parentNode
      ) {
        const handler = handlers.get(node)?.get(name);
        if (handler) {
          act(handler(payload(name, e)));
          return;
        }
      }
    });
  };

  const element = (t: unknown, props: unknown, list: unknown): Element => {
    const el = document.createElement(named(names.tag, t));
    for (const prop of consItems(props)) {
      const p = prop as Data;
      const attribute = named(names.attribute, last(p, 2));
      bind((value) => showAttribute(el, attribute, value), last(p, 1));
    }
    const own = new Map<string, (payload: unknown) => unknown>();
    for (const handler of items(list)) {
      const h = handler as Data;
      const name = named(names.event, last(h, 2));
      own.set(name, (x) => apply(last(h, 1), x));
      listen(name);
    }
    handlers.set(el, own);
    return el;
  };

  // A boundary shows its fallback while any binding inside it waits (or
  // fails), and its content otherwise. Both are built once.
  const boundary = (fallback: unknown, content: unknown, failure: boolean): Node => {
    const box = document.createElement("span");
    box.style.display = "contents";
    const shown = view(fallback);
    let inner: Node | null = null;
    const state: Boundary = {
      waiting: new Set(),
      failing: new Set(),
      update() {
        if (inner === null) return;
        const blocked = failure ? state.failing.size > 0 : state.waiting.size > 0;
        const wanted = blocked ? shown : inner;
        if (box.firstChild !== wanted) box.replaceChildren(wanted);
      },
    };
    const outer = failure ? errors : suspense;
    if (failure) errors = state;
    else suspense = state;
    inner = view(content);
    if (failure) errors = outer;
    else suspense = outer;
    state.update();
    return box;
  };

  const view = (v: unknown): Node => {
    const d = v as Data;
    switch (d.tag) {
      case 0:
        return document.createTextNode(last(d, 1) as string);
      case 1: {
        const node = document.createTextNode("");
        bind((value) => (node.data = value as string), last(d, 1));
        return node;
      }
      // `ui.core` erases the kind proofs (decision 1356), so the tag sits
      // right before the properties.
      case 2: {
        const el = element(last(d, 4), last(d, 3), last(d, 2));
        for (const child of consItems(last(d, 1))) el.append(view(child));
        return el;
      }
      case 3:
        return element(last(d, 3), last(d, 2), last(d, 1));
      case 6:
        return boundary(last(d, 2), last(d, 1), false);
      case 7:
        return boundary(last(d, 2), last(d, 1), true);
      case 9:
        return view(setup(last(d, 1)));
      default:
        throw new Error("ui runtime: this view is not supported yet");
    }
  };

  root.replaceChildren(view(setup(component)));
}
