#!/bin/sh
set -eu

# Platform bootstrap only. Development tasks are implemented in .x/x.ml.
case "$0" in
    */*) CDPATH= cd -- "${0%/*}" ;;
esac

task=_build/default/.x/x.exe
if [ -f "$task" ] && [ -x "$task" ] &&
    [ ! .x/x.ml -nt "$task" ] && [ ! .x/test_run.ml -nt "$task" ] &&
    [ ! .x/dev_environment.ml -nt "$task" ]; then
    exec "$task" "$@"
elif command -v nix >/dev/null 2>&1; then
    exec nix run .#x -- "$@"
elif command -v ocaml >/dev/null 2>&1; then
    exec ocaml -I +unix unix.cma .x/bootstrap.ocaml --system "$@"
elif command -v opam >/dev/null 2>&1; then
    exec opam exec -- ocaml -I +unix unix.cma .x/bootstrap.ocaml --system "$@"
fi

printf '%s\n' 'x: install Nix or OCaml and opam to bootstrap development tasks.' >&2
exit 1
