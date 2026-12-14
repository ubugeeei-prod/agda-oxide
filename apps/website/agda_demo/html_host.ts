// Mounts the markup counter. The runtime reads the handlers from the view,
// so this host attaches no event handler of its own.
import { attribute, counter, event, tag } from "./generated/html_counter.mjs";
import { mount } from "./ui_runtime.ts";

const root = document.getElementById("html-app");
if (root) mount(root, counter(undefined), { tag, attribute, event });
