// The host of an Agda program written in the Elm architecture. Agda describes
// the page as data; this module is the only code that touches the DOM. The
// types come from the declarations ag2o writes beside the compiled module.
import { init, update, view } from "./generated/counter.mjs";
import type { Attribute, Html, List, Message, Model } from "./generated/counter.mjs";

function* items<A>(list: List<A>): Generator<A> {
  for (let cell = list; cell.tag === 1; cell = cell.f1) yield cell.f0;
}

function render(html: Html<Message>, dispatch: (message: Message) => void): Node {
  if (html.tag === 0) return document.createTextNode(html.f0);
  const element = document.createElement(html.f0);
  for (const attribute of items<Attribute<Message>>(html.f1)) {
    if (attribute.tag === 0) element.className = attribute.f0;
    else {
      const message = attribute.f0;
      element.addEventListener("click", () => dispatch(message));
    }
  }
  for (const child of items(html.f2)) element.append(render(child, dispatch));
  return element;
}

export function mount(root: HTMLElement): void {
  let model: Model = init;
  const draw = () => root.replaceChildren(render(view(model), dispatch));
  const dispatch = (message: Message) => {
    model = update(message, model);
    draw();
  };
  draw();
}

const root = document.getElementById("app");
if (root) mount(root);
