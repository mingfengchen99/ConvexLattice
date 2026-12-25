#!/usr/bin/env bash
# Run from any directory after fetching the pinned mathlib cache.
set -euo pipefail
cd "$(dirname "$0")/.."

scratch=$(mktemp -d)
trap 'rm -rf "$scratch"' EXIT

printf '\n== Toolchain and build ==\n'
lean --version
lake --no-cache --wfail build ConvexGraph

printf '\n== Statements and transitive axiom dependencies ==\n'
lake --no-cache env lean -DwarningAsError=true Statements.lean
lake --no-cache env lean -DwarningAsError=true Audit.lean

printf '\n== Combined kernel replay ==\n'
lake --no-cache env lean -DwarningAsError=true --run Replay.lean

printf '\n== Kernel replay by module ==\n'
lake --no-cache env leanchecker -v ConvexGraph 2>&1 | tee "$scratch/replay"
if grep -Fq 'leanchecker found a problem' "$scratch/replay"; then
  exit 1
fi

# A new module outside the import tree would otherwise escape both audits.
{
  echo ConvexGraph
  find ConvexGraph -type f -name '*.lean' | sed -e 's/\.lean$//' -e 's|/|.|g'
} | LC_ALL=C sort > "$scratch/expected"
awk '$1 == "replaying" {print $2}' "$scratch/replay" | LC_ALL=C sort > "$scratch/actual"
if ! diff -u "$scratch/expected" "$scratch/actual"; then
  echo 'The ConvexGraph import tree and the source files disagree.' >&2
  exit 1
fi
printf '\nVerified all %s project modules.\n' "$(awk 'END {print NR}' "$scratch/actual")"
