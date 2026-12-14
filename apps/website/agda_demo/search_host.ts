// Mounts the markup search box. Its task fetches "/search?q=…"; this page
// has no server, so the host answers from a word list after a short delay,
// and fails for a query with "!" so the error boundary can be seen.
import { attribute, event, search, tag } from "./generated/search.mjs";
import { mount } from "./ui_runtime";

const words = ["agda", "cubical", "dependent", "induction", "record", "signal", "universe"];

const host = {
  fetchText(url: string): Promise<string> {
    const query = new URL(url, location.href).searchParams.get("q") ?? "";
    return new Promise((resolve, reject) =>
      setTimeout(() => {
        if (query.includes("!")) reject(new Error("no results"));
        else resolve(words.filter((w) => w.includes(query.toLowerCase())).join(", ") || "none");
      }, 300),
    );
  },
};

const root = document.getElementById("search-app");
if (root) mount(root, search(undefined), { tag, attribute, event }, host);
