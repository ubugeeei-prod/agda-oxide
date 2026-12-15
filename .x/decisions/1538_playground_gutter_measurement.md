# Measure the playground gutter and code in one frame

On `fc541fb85`, the desktop heading check saw the opening module's first
token, then received a null bounding box and computed a gap of `NaN`.
The same build passed five isolated runs and a full rerun. Monaco can
replace tokens between a visibility assertion and a separate measurement.

Read the first line number and the module token in one synchronous browser
callback. Allow up to five seconds for both to be visible with nonempty
boxes. Return the gutter position and gap as numbers so a later render
cannot invalidate the measurement. Check the 12-pixel minimum once outside
the wait. Keep the original alignment tolerance for the running head,
title and description.

The phone, desktop and inspector resize checks each passed five runs.
A separate Chromium page with fixed positions passed at a 12-pixel gap.
Moving the code one pixel closer failed the gap assertion, and shifting
the title one pixel failed the alignment assertion. All 28 playground
browser tests passed across Chromium and emulated iPhone WebKit,
including the Wasm check of every curated example.
