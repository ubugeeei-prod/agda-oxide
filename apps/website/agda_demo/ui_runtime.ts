// The runtime of `ui.core` components compiled by ag2o build --target js.
//
// A component is a setup program that ends in a view. The runtime runs the
// setup (creating cells), mounts the view once, binds every signal to the
// node or attribute it shows, and delegates events from the root to the
// handlers each element declares: a handler receives the event's payload
// (nothing for a click, the input's value for input) and its action runs as
// one batch, after which only the bindings that read a changed cell rerun.
// There is no virtual DOM.
//
// Values arrive in the backend's representation: constructors are
// `{ tag, f0, … }`, and implicit index arguments such as availabilities are
// retained fields. The runtime therefore reads each constructor's payload
// from its last fields, which stay put when an index is erased.

type Data = { readonly tag: number; readonly [field: string]: unknown };

export interface Names {
  tag(t: unknown): string;
  attribute(a: unknown, b: unknown, attr: unknown): string;
  event(a: unknown, b: unknown, event: unknown): string;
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

function* items(list: unknown): Generator<unknown> {
  for (let cell = list as Data; cell.tag === 1; cell = cell.f1 as Data) yield cell.f0;
}

function* consItems(list: unknown): Generator<unknown> {
  for (let cell = list as Data; cell.tag === 1; cell = last(cell, 1) as Data) yield last(cell, 2);
}

const apply = (f: unknown, ...args: unknown[]) =>
  args.reduce((g, a) => (g as (x: unknown) => unknown)(a), f);

// The current value of a signal, recording the cells it reads.
function read(signal: unknown, cells: Set<Cell>): unknown {
  const s = signal as Data;
  switch (s.tag) {
    case 0: {
      const cell = s.f0 as Cell;
      cells.add(cell);
      return cell.value;
    }
    case 1:
      return s.f0;
    case 2:
      return apply(last(s, 2), read(last(s, 1), cells));
    case 3:
      return apply(last(s, 3), read(last(s, 2), cells), read(last(s, 1), cells));
    default:
      throw new Error("ui runtime: asynchronous signals are not supported yet");
  }
}

export function mount(root: Element, component: unknown, names: Names): void {
  const pending = new Set<Binding>();
  const handlers = new WeakMap<EventTarget, Map<string, (payload: unknown) => unknown>>();
  const listening = new Set<string>();

  const bind = (show: (value: unknown) => void, signal: unknown) => {
    const binding: Binding = {
      cells: new Set(),
      run() {
        for (const cell of binding.cells) cell.readers.delete(binding);
        binding.cells = new Set();
        show(read(signal, binding.cells));
        for (const cell of binding.cells) cell.readers.add(binding);
      },
    };
    binding.run();
  };

  // Run an action program; the bindings of changed cells rerun once at the
  // end, as one batch.
  const act = (program: unknown) => {
    let p = program as Data;
    while (p.tag === 1) {
      const op = p.f0 as Data;
      let result: unknown;
      switch (op.tag) {
        case 3: {
          const cell = op.f0 as Cell;
          cell.value = op.f1;
          cell.readers.forEach((b) => pending.add(b));
          break;
        }
        case 4: {
          const cell = op.f0 as Cell;
          cell.value = apply(op.f1, cell.value);
          cell.readers.forEach((b) => pending.add(b));
          break;
        }
        case 5:
          result = read(last(op, 1), new Set());
          break;
        default:
          throw new Error("ui runtime: this action is not supported yet");
      }
      p = apply(p.f1, result) as Data;
    }
    const batch = [...pending];
    pending.clear();
    batch.forEach((b) => b.run());
  };

  // Payloads by event name.
  const payload = (name: string, e: Event): unknown =>
    name === "input"
      ? (e.target as HTMLInputElement).value
      : name === "keydown"
        ? (e as KeyboardEvent).key
        : undefined;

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
    const el = document.createElement(names.tag(t));
    for (const prop of consItems(props)) {
      const p = prop as Data;
      const attribute = names.attribute(undefined, undefined, last(p, 2));
      bind(
        (v) => {
          if (v === false || v === null || v === undefined) el.removeAttribute(attribute);
          else
            el.setAttribute(
              attribute,
              typeof v === "string" ? v : typeof v === "bigint" ? v.toString() : "",
            );
        },
        last(p, 1),
      );
    }
    const own = new Map<string, (payload: unknown) => unknown>();
    for (const handler of items(list)) {
      const h = handler as Data;
      const name = names.event(undefined, undefined, last(h, 2));
      own.set(name, (x) => apply(last(h, 1), x));
      listen(name);
    }
    handlers.set(el, own);
    return el;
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
      case 2: {
        const el = element(last(d, 5), last(d, 3), last(d, 2));
        for (const child of consItems(last(d, 1))) el.append(view(child));
        return el;
      }
      case 3:
        return element(last(d, 5), last(d, 2), last(d, 1));
      case 9:
        return view(setup(last(d, 1)));
      default:
        throw new Error("ui runtime: this view is not supported yet");
    }
  };

  // Run a component's setup, creating its cells, and return its view.
  const setup = (program: unknown): unknown => {
    let p = program as Data;
    while (p.tag === 1) {
      const op = p.f0 as Data;
      if (op.tag !== 0) throw new Error("ui runtime: only cells are supported in setup");
      const cell: Cell = { value: op.f0, readers: new Set() };
      p = apply(p.f1, cell) as Data;
    }
    return p.f0;
  };

  root.replaceChildren(view(setup(component)));
}
