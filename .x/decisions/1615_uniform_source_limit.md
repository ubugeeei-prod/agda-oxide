# 1615. Apply the 666-line limit to every authored source

The final split reduced unify.ml from 7,576 lines to 506. The strict
report on 24031ef61 found no remaining exceptions. Delete the migration
table from decision 1595 and its parser. Leaving a blank line in that
table after the last removal broke the workspace audit on af810eda0.
The standalone report and check now call the same function.

Count an unterminated last line and preserve descending size order with
path ties. Generated output, external fixtures, data and documentation
remain out of scope. The 43 focused verifier, invocation and workspace
audit cases passed. A temporary Agda file with 666 lines passed the live
report. Appending a final comment without a newline made the report
name that file, count 667 lines and exit 1. Removing the probe restored
a successful report.
