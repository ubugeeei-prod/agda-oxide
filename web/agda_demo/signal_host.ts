// The host of the signal-based counter from lane B's `ui` library. Agda
// mounts the view once and, for each click, commits one batch to its signal
// runtime and returns the DOM patch of that batch's sweep. This module
// renders the first DOM and then only applies patches to the live nodes.
import { click, current, start } from "./generated/signal_counter.mjs";
import type { Children, List, Maybe, Node as View, Patch } from "./generated/signal_counter.mjs";

function* items<A>(list: List<A>): Generator<A> {
  for (let cell = list; cell.tag === 1; cell = cell.f1) yield cell.f0;
}

function value(maybe: Maybe<string>): string | null {
  return maybe.tag === 0 ? maybe.f0 : null;
}

function render(view: View): globalThis.Node {
  if (view.tag === 0) return document.createTextNode(view.f0);
  const element = document.createElement(view.f0);
  for (const { fst, snd } of items(view.f1)) {
    const v = value(snd);
    if (v !== null) element.setAttribute(fst, v);
  }
  for (const child of items(view.f2)) element.append(render(child));
  return element;
}

// Apply a patch to the DOM node that shows `view`, as ui.dom.patch does to
// the model.
function apply(node: globalThis.Node, view: View, patch: Patch): void {
  switch (patch.tag) {
    case 0:
      return;
    case 1:
      if (node instanceof Text) node.data = patch.f0;
      else (node as ChildNode).replaceWith(patch.f0);
      return;
    case 2:
      (node as ChildNode).replaceWith(render(patch.f0));
      return;
    case 3: {
      if (view.tag !== 1 || !(node instanceof Element)) return;
      const attributes = [...items(view.f1)];
      [...items(patch.f0)].forEach((change, index) => {
        const attribute = attributes[index];
        if (change.tag === 1 || attribute === undefined) return;
        const v = value(change.f0);
        if (v === null) node.removeAttribute(attribute.fst);
        else node.setAttribute(attribute.fst, v);
      });
      children(node, view, patch.f1);
    }
  }
}

function children(node: Element, view: View & { tag: 1 }, change: Children): void {
  if (change.tag === 1) {
    node.replaceChildren(...[...items(change.f0)].map(render));
    return;
  }
  const live = [...node.childNodes];
  const shown = [...items(view.f2)];
  [...items(change.f0)].forEach((patch, index) => {
    if (live[index] && shown[index]) apply(live[index], shown[index], patch);
  });
}

export function mount(root: HTMLElement): void {
  let screen = start;
  const dom = render(current(screen));
  root.replaceChildren(dom);
  // The counter has one handler, on its button. Event delegation by the
  // view's handlers belongs to the generated DOM code of the UI IR.
  root.addEventListener("click", (event) => {
    if (!(event.target instanceof Element) || !event.target.closest("button")) return;
    const shown = current(screen);
    const { fst, snd } = click(screen);
    apply(dom, shown, snd);
    screen = fst;
  });
}

const root = document.getElementById("signal-app");
if (root) mount(root);
