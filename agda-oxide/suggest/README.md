# Language-model suggestions

`ag2o lsp` can ask a language model for terms that fill a goal and for an
explanation of a goal or an error. The feature is **off** until you configure
a provider command. ag2o never contacts a network service itself and stores
no keys: the command you configure does that, with your own credentials.

Every suggested term is checked by ag2o before an editor sees it as a fill:
the whole document is checked again with the term in the goal's place, as for
[the offline search](../prove/README.md). A suggestion the checker refuses is
returned under `rejected` with the checker's message and is never offered as
an edit. An explanation is prose that nothing checks; it is always returned
with `verified: false`, and editors label it as unverified.

## Turning it on

Pass `initializationOptions.ag2o.suggest` when the editor starts the server:

```json
{
  "ag2o": {
    "suggest": {
      "command": ["ag2o-claude-provider"],
      "model": "claude-sonnet-5-5",
      "sendContext": true,
      "sendSource": false,
      "sourceLines": 5,
      "timeoutSeconds": 20,
      "maxSuggestions": 5
    }
  }
}
```

| Field | Default | Meaning |
| --- | --- | --- |
| `command` | none: off | The program and its arguments, run without a shell. |
| `model` | none | Passed to the provider unchanged. |
| `sendContext` | `true` | Send the goal's local variables and their types. |
| `sendSource` | `false` | Send `sourceLines` lines before and after the position. |
| `sourceLines` | 5 | At most 40. |
| `timeoutSeconds` | 20 | At most 60; the provider is killed after it. |
| `maxSuggestions` | 5 | At most 16; also the number of checks ag2o runs. |

A malformed setting leaves the feature off, and each request reports why.

## What is sent

One JSON object on the provider's standard input, at most 256 KiB:

```json
{
  "protocol": "ag2o-suggest/1",
  "task": "fill",
  "language": "agda",
  "model": "claude-sonnet-5-5",
  "maxSuggestions": 5,
  "goal": "m ≡ n",
  "context": [{ "name": "p", "type": "n ≡ m" }],
  "source": "…",
  "diagnostic": "…",
  "rejected": [{ "text": "refl", "reason": "…" }]
}
```

`task` is `fill` or `explain`. `goal` is the type ag2o prints for the goal.
`context` appears only with `sendContext`, `source` only with `sendSource`.
`diagnostic` carries the checker's messages at the position for `explain`.
`rejected` lists proposals the checker already refused, when the request
has any; the server does not send it yet.
Nothing else from your files, environment, or workspace is sent. Each text is
cut at 16 KiB, and the context and source are dropped first when the request
would exceed its budget.

## What the provider answers

One JSON object on standard output, at most 1 MiB, then exit status 0:

```json
{ "suggestions": ["sym p"], "explanation": "…" }
```

or `{ "error": "message" }`. Suggestions are single-line Agda expressions for
the goal; empty, multi-line, and longer than 4 KiB entries are dropped, as are
entries past `maxSuggestions`. Standard error goes to the server's log.

## Writing a provider

Any program that speaks this protocol works: a local model, a remote API, or a
fixed script for tests. The prompt is the provider's choice. For Claude, read
the request, ask the Messages API with your own `ANTHROPIC_API_KEY`, and print
the reply; a sketch with `curl` and `jq`:

```sh
#!/bin/sh
request=$(cat)
prompt=$(printf '%s' "$request" | jq -r '"Fill this Agda goal. Answer with JSON {\"suggestions\": [...], \"explanation\": \"...\"} only.\n" + tojson')
curl -s https://api.anthropic.com/v1/messages \
  -H "x-api-key: $ANTHROPIC_API_KEY" -H "anthropic-version: 2023-06-01" \
  -H "content-type: application/json" \
  -d "$(jq -n --arg p "$prompt" --arg m "${AG2O_MODEL:-claude-sonnet-5-5}" \
        '{model: $m, max_tokens: 1024, messages: [{role: "user", content: $p}]}')" \
  | jq -r '.content[0].text'
```

`claude-opus-5-5` gives the strongest proposals, `claude-sonnet-5-5` a good
balance, and `claude-haiku-5-5` the fastest replies. ag2o does not depend on
any of them; the model name is only passed through.

## Layout

`suggest.ml` parses the configuration, builds requests and parses replies as
pure values. `agda-oxide/lsp/assist.ml` serves `ag2o/suggest` and
`ag2o/explain` and checks suggestions with `Fill.check_texts`. The executable
root runs the provider (`Cli_io.suggestion_provider` in
`agda-oxide/bin/cli_io.ml`, process spawning in `agda-oxide/bin/agx.ml`).
`suggest.agda` proves that a configuration without a command calls nothing and
that disabled fields are never sent.
