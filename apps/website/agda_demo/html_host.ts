// Mounts the markup counter. The runtime reads the handlers from the view,
// so this host attaches no event handler of its own.
import { attribute, counter, event, tag } from "./generated/html_counter.mjs";
import { mount } from "./ui_runtime";

const root = document.getElementById("html-app");
// The counter performs no task, so the host lends no fetch.
const host = {
  fetchText: () => Promise.reject(new Error("the counter fetches nothing")),
};
if (root) mount(root, counter(undefined), { tag, attribute, event }, host);
