# Keep the coverage breakdown readable on phones

The progress page needed 375 pixels in the 320-pixel Website check
on `06d9737ad` and 370 locally. The second column put its whole
description in a single line. Allowing the heading to wrap still
split the first column into fragments of words.

Explain both outcomes before the table and keep the column headings
short. The counts, numeric alignment and viewport test stay unchanged.
All six documentation browser tests passed on the built pages.
Chromium reported no horizontal overflow at widths of 320, 375, 520,
521, 600, 768 and 1280 pixels.
