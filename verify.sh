#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
lake build
lake env lean Tests.lean

# An ordinary module import hides private helpers. Give the audit access
# to every proof module, including private declarations, in one Lean run.
{
  sed '/^module$/q' Audit.lean
  shopt -s globstar
  for file in DSA/**/*.lean; do
    name=${file%.lean}
    printf 'import all %s\n' "${name//\//.}"
  done
  sed '1,/^module$/d' Audit.lean
} | lake env lean --stdin
