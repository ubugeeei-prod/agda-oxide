// The documentation's one script: a copy button on every code block. Shell
// blocks with prompts or output carry the bare commands in `data-copy`,
// which the build derives; other blocks copy their text.

// The copy button's accessible name, by the block's language.
const labels: Record<string, string> = {
  agda: "Copy the Agda code",
  sh: "Copy the commands",
  shell: "Copy the commands",
  console: "Copy the commands",
};

const announcer = document.createElement("p");
announcer.className = "visually-hidden";
announcer.setAttribute("role", "status");
document.body.append(announcer);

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

for (const code of document.querySelectorAll<HTMLElement>("article pre > code")) {
  const pre = code.parentElement as HTMLElement;
  const language = /language-(\w+)/.exec(code.className)?.[1] ?? "";
  const label = labels[language] ?? "Copy the code";
  const button = document.createElement("button");
  button.type = "button";
  button.className = "copy-code";
  button.textContent = "Copy";
  button.setAttribute("aria-label", label);
  let reset: ReturnType<typeof setTimeout> | undefined;
  button.addEventListener("click", async () => {
    const copied = await write(code.dataset.copy ?? code.textContent ?? "");
    button.textContent = copied ? "Copied" : "Copy failed";
    button.setAttribute("aria-label", copied ? "Copied" : "Copy failed");
    button.dataset.state = copied ? "copied" : "failed";
    announcer.textContent = copied ? "Copied to the clipboard" : "Could not copy";
    clearTimeout(reset);
    reset = setTimeout(() => {
      button.textContent = "Copy";
      button.setAttribute("aria-label", label);
      delete button.dataset.state;
      announcer.textContent = "";
    }, 2000);
  });
  pre.append(button);
}
