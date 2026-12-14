// The documentation's one script: a copy button on every code block.

import { addCopyButtons } from "../playground/src/code_copy";

const labels: Record<string, string> = {
  agda: "Copy the Agda code",
  sh: "Copy the commands",
  shell: "Copy the commands",
  console: "Copy the commands",
};

const article = document.querySelector("article");
if (article) {
  addCopyButtons(article, {
    copy: "Copy",
    copied: "Copied",
    failed: "Copy failed",
    announceCopied: "Copied to the clipboard",
    announceFailed: "Could not copy",
    label: (language) => labels[language] ?? "Copy the code",
  });
}
