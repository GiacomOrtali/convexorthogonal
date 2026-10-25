#!/bin/bash
# Script di setup per l'ambiente Codex (gira con accesso a internet).
set -e
# 1. installa elan (gestore delle versioni di Lean)
curl -sSf https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh | sh -s -- -y --default-toolchain none
source "$HOME/.elan/env"
echo 'source "$HOME/.elan/env"' >> "$HOME/.bashrc"
# 2. allinea la versione di Lean a quella di Mathlib master
curl -sSf https://raw.githubusercontent.com/leanprover-community/mathlib4/master/lean-toolchain -o lean-toolchain
# 3. scarica Mathlib e la sua cache compilata
lake update
lake exe cache get
# 4. prima compilazione (gli errori non bloccano il setup)
lake build || true
