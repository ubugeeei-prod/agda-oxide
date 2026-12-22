# 1Lab coverage at d45acb1d16acb2472ade6f1cfbad4ba00867ad1c

| Measure | Checked | Rate |
| --- | ---: | ---: |
| All pinned files | 0 / 763 | 0% |
| Files accepted by Agda 2.8.0 | 0 / 0 | N/A |

The 763 exclusions have a common dependency. Run Agda 2.8.0
in separate fresh exports of src, including 1lab.agda-lib for
the first command. The manifest supplies no flags, so the second
command also tests the include path alone.

```sh
rtk proxy agda --no-default-libraries src/Prim/Type.lagda.md
rtk proxy agda --no-libraries -i src src/Prim/Type.lagda.md
```

Both commands exit 42. The first reports OptionError at
1lab.agda-lib:1.1 for the unrecognized option `--quote-metas`.
The second reports NotInScope at src/Prim/Type.lagda.md:13.1-32
for `Typeω` in the TYPEOMEGA binding.

## Import evidence

Start with all tracked .agda and .lagda.md files under src.
Strip the extension and replace directory separators by dots.
Read import and open import declarations outside comments, using
Agda fences for Markdown. Start at Prim.Type and follow the
reverse imports one layer at a time. The [table](imports.tsv)
records a direct import and its one-based source line for each
other module. Following the chosen edge reduces distance by one.
The checkout and the separate source export gave identical tables.

| Distance to Prim.Type | Files |
| ---: | ---: |
| 0 | 1 |
| 1 | 8 |
| 2 | 102 |
| 3 | 526 |
| 4 | 126 |

This accounts for 762 importers through source dependencies.
Only Prim.Type was submitted to the two commands above.
