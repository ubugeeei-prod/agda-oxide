// Mount the infoview in its host: the element `#ag2o-infoview`, or the body.

import "../theme.css";
import "../infoview.css";
import "../infoview_parts.css";
import "../infoview_controls.css";
import { Infoview } from "./app";
import { h } from "./dom";
import { detect } from "./host";

const mount = () => {
  const root =
    document.getElementById("ag2o-infoview") ??
    document.body.appendChild(h("div", { id: "ag2o-infoview" }));
  const transport = detect();
  if (!transport) {
    root.classList.add("ag2o-infoview");
    root.replaceChildren(
      h(
        "div",
        { class: "empty" },
        h("h1", {}, "Ag2O infoview"),
        h(
          "p",
          {},
          "This page needs a host. Open it from your editor: run the command ag2o.openInfoview, or start the server with ag2o lsp --infoview.",
        ),
      ),
    );
    return;
  }
  const view = new Infoview(root, transport);
  (globalThis as unknown as { ag2oInfoview: Infoview }).ag2oInfoview = view;
};

// Mount after every module of the page has run, so a page can install its
// host in a module that imports this one.
if (document.readyState === "loading") document.addEventListener("DOMContentLoaded", mount);
else queueMicrotask(mount);
