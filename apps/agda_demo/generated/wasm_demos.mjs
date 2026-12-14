// Trusted bindings: ffi_js.dom.Document-createElement, ffi_js.dom.Document-createTextNode, ffi_js.dom.Document-getElementById, ffi_js.dom.Element-as-Node, ffi_js.dom.Element-removeAttribute, ffi_js.dom.Element-setAttribute, ffi_js.dom.EventTarget-addEventListener, ffi_js.dom.Node-appendChild, ffi_js.dom.Node-as-EventTarget, ffi_js.dom.Node-removeChild, ffi_js.dom.Text-as-Node, ffi_js.dom.Window-document, ffi_js.dom.set-Node-textContent, ffi_js.dom.set-Text-data, ffi_js.dom.window, ffi_js.effect._>>=_, ffi_js.effect.pure, ffi_js.ref.get, ffi_js.ref.new, ffi_js.ref.put, ffi_ui.run.event-key, ffi_ui.run.event-value, ffi_ui.run.set-value, ffi_ui.run.unsupported
export function imports(exports) {
  const $callback = (f) => (x) => { const e = exports(); e.__run(e.__apply(f, x)); };
  return { ffi: {
    "3": ((f) => (a0) => f(a0))((m) => { throw new Error("ui runtime: " + m + " is not supported yet"); }),
    "6": ((f) => (a0) => f(a0))((e) => e.key),
    "7": ((f) => (a0) => f(a0))((e) => e.target.value),
    "8": ((f) => (a0, a1) => f(a0, a1))((e, v) => { if (e.value !== v) e.value = v; }),
    "9": ((f) => (a0, a1, a2) => f(a0, a1, a2))((self, a0, a1) => void (self.setAttribute(a0, a1))),
    "10": ((f) => (a0, a1) => f(a0, a1))((self, a0) => void (self.removeAttribute(a0))),
    "11": ((f) => (a0, a1, a2) => f(a0, a1, $callback(a2)))((self, a0, a1) => void (self.addEventListener(a0, a1))),
    "13": ((f) => (a0, a1) => f(a0, a1))((self, a0) => self.createElement(a0)),
    "14": ((f) => (a0, a1) => f(a0, a1))((self, a0) => self.createTextNode(a0)),
    "15": ((f) => (a0, a1) => f(a0, a1))((self, a0) => self.removeChild(a0)),
    "16": ((f) => (a0, a1) => f(a0, a1))((self, a0) => self.appendChild(a0)),
    "17": ((f) => () => f())(() => globalThis),
    "18": ((f) => (a0, a1) => f(a0, a1))((self, v) => { self.data = v; }),
    "19": ((f) => (a0, a1) => f(a0, a1))((self, a0) => self.getElementById(a0)),
    "20": ((f) => (a0) => f(a0))((self) => self.document),
    "21": ((f) => (a0, a1) => f(a0, a1))((self, v) => { self.textContent = v; }),
  } };
}
const $strings = (exports) => ({
  length: (s) => s.length,
  charCodeAt: (s, i) => s.charCodeAt(i),
  concat: (a, b) => a + b,
  substring: (s, start, end) => s.substring(start, end),
  equals: (a, b) => a === b,
  fromCharCodeArray: (array, start, end) => {
    let s = "";
    for (let i = start; i < end; i++) s += String.fromCharCode(exports().__unit_at(array, i));
    return s;
  },
});
export async function instantiate(bytes) {
  let instance;
  const exports = () => instance.exports;
  const module = await WebAssembly.compile(bytes, { builtins: ["js-string"], importedStringConstants: "'" });
  // An engine that applied the builtins no longer lists their imports.
  const imported = { ...imports(exports) };
  const constants = {};
  for (const { module: from, name } of WebAssembly.Module.imports(module)) {
    if (from === "wasm:js-string") imported[from] = $strings(exports);
    if (from === "'") constants[name] = name;
  }
  if (Object.keys(constants).length > 0) imported["'"] = constants;
  instance = await WebAssembly.instantiate(module, imported);
  return instance.exports;
}
