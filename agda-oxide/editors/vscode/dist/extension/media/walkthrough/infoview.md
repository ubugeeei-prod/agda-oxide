# Read the infoview

The infoview beside the editor follows the cursor. Inside a goal it shows
the goal's type, what changed since the last edit, and the context, which
you can filter. Outside a goal it shows the type of the name at the cursor
and the messages there.

Click a name to open its definition, or hover it for its type. The command
bar runs Agda's commands on the goal, and the timeline replays every state
the proof passed through. `C-c C-i` or the editor title button toggles it.
