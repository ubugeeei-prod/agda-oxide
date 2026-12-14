// Mounts the markup counter and the keyed todo list twice. The Wasm build
// runs the UI runtime written in Agda (ffi_ui.run) inside the module and
// reaches the DOM only through its imports; the JavaScript build of the
// same Agda is the differential that the browser tests compare against.
import { instantiate } from "./generated/wasm_demos.mjs";
import { counter_at, todos_at } from "./generated/wasm_demos_js.mjs";

interface Demos {
  __run(action: unknown): unknown;
  counter_at(id: string): unknown;
  todos_at(id: string): unknown;
}

const run = (action: unknown) => (action as () => void)();

async function start() {
  const response = await fetch(new URL("./generated/wasm_demos.wasm", import.meta.url));
  const wasm = (await instantiate(await response.arrayBuffer())) as unknown as Demos;
  wasm.__run(wasm.counter_at("wasm-counter"));
  wasm.__run(wasm.todos_at("wasm-todos"));
}

run(counter_at("js-counter"));
run(todos_at("js-todos"));
void start();
