#!/bin/bash
# Usa le versioni di Lean e Mathlib già verificate nel progetto.
set -eo pipefail
cd "$(dirname "$0")"

if [ -f "$HOME/.elan/env" ]; then
  source "$HOME/.elan/env"
fi
if ! command -v lake >/dev/null 2>&1; then
  curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
  source "$HOME/.elan/env"
fi

lake exe cache get
lake build
