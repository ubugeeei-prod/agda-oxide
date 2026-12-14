// Copy buttons for static code blocks, shared by the documentation and the
// tutorial. A block whose copy differs from its text, such as a shell
// session with prompts and output, carries the copy in `data-copy`, which
// the build derives; other blocks copy their text.

/** What the buttons say, in the page's language. */
export type CopyWords = {
  copy: string;
  copied: string;
  failed: string;
  announceCopied: string;
  announceFailed: string;
  /** The button's accessible name for a block in `language`. */
  label: (language: string) => string;
};

async function write(text: string) {
  try {
    await navigator.clipboard.writeText(text);
    return true;
  } catch {
    // Without the asynchronous clipboard, copy a selection of a hidden field.
    const field = document.createElement("textarea");
    field.value = text;
    field.setAttribute("readonly", "");
    field.className = "visually-hidden";
    document.body.append(field);
    field.select();
    const copied = document.execCommand("copy");
    field.remove();
    return copied;
  }
}

/** Give every `pre > code` under `root` a copy button. The result is
    announced through a polite live region, which is not a `status` role so
    that a page's own status stays the only one. */
export function addCopyButtons(root: ParentNode, words: CopyWords) {
  const announcer = document.createElement("p");
  announcer.className = "visually-hidden";
  announcer.setAttribute("aria-live", "polite");
  document.body.append(announcer);
  for (const code of root.querySelectorAll<HTMLElement>("pre > code")) {
    const pre = code.parentElement as HTMLElement;
    const label = words.label(/language-(\w+)/.exec(code.className)?.[1] ?? "");
    const button = document.createElement("button");
    button.type = "button";
    button.className = "copy-code";
    button.textContent = words.copy;
    button.setAttribute("aria-label", label);
    let reset: ReturnType<typeof setTimeout> | undefined;
    button.addEventListener("click", async () => {
      const copied = await write(code.dataset.copy ?? code.textContent ?? "");
      const said = copied ? words.copied : words.failed;
      button.textContent = said;
      button.setAttribute("aria-label", said);
      button.dataset.state = copied ? "copied" : "failed";
      announcer.textContent = copied ? words.announceCopied : words.announceFailed;
      clearTimeout(reset);
      reset = setTimeout(() => {
        button.textContent = words.copy;
        button.setAttribute("aria-label", label);
        delete button.dataset.state;
        announcer.textContent = "";
      }, 2000);
    });
    pre.append(button);
  }
}
