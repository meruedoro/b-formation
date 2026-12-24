#!/bin/sh
# bf: run the B-formation command line from this folder. Set BF_PYTHON to use another Python.
HERE="$(cd "$(dirname "$0")" && pwd)"
PY="${BF_PYTHON:-python3}"
PYTHONPATH="$HERE${PYTHONPATH:+:$PYTHONPATH}" exec "$PY" -m bfcli "$@"
