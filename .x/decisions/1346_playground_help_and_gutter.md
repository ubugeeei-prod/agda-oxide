# Move the input method reference into a help dialog and narrow the gutter

The owner asked whether the input method needed its own inspector tab, and
suggested a help icon instead. The owner also found too much space left of
the playground's heading and code.

## Decision

- The inspector keeps two tabs, Diagnostics and Outline. A help button beside
  Share, named "Help", opens a modal dialog with the input method's reference
  and a search over its abbreviations and symbols, the keyboard shortcuts of
  the editor, the examples menu, the separator, and the inspector's tabs, and
  short notes on checking, hover, definitions, highlighting, and share links.
  A native `<dialog>` gives the modal focus handling; Escape (even from the
  search), the close button, and a click outside close it, and focus returns
  to the button. The search starts focused except on coarse pointers, where it
  would raise the keyboard. The reference never inserted symbols, so the
  dialog does not either; the symbol keys above the editor on phones remain.
- The gutter is narrow. The editor starts 2 pixels from the paper's edge, the
  line numbers take only the digits the line count needs (`lineNumbersMinChars`
  2, growing with the count), the glyph margin and folding are off, and 8
  pixels (6 on narrow screens) separate the numbers from the code. For modules
  under 100 lines the code starts 29 pixels inside the paper on the desktop
  and 27 on narrow screens, against the inspector's 28 to 46 pixel right
  margin; the line numbers sit in the stone's 24-pixel border. The heading
  follows the code through the existing measurement, so it moved with it.
- On screens up to 520 pixels Share shows a link icon with its name kept for
  assistive technology, and the running head's buttons sit without gaps, so
  Share, Help, and Examples fit at 320 pixels. Help has a 44-pixel target on
  screens up to 820 pixels.

## Evidence

Measured from the paper's left edge, the code and the heading start at 64
pixels before and 29 after at 1800, 1363, and 1000 pixels wide, and at 43 before
and 27 after at 700 pixels and on phones. The browser tests open the help,
search it, close it with Escape and with a click outside, check its fit and
targets at 320 pixels, switch the two inspector tabs, and keep the heading
aligned with the code within a pixel on the desktop and on a phone.
