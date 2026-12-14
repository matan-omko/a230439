#!/usr/bin/env bash
# Optional sequential check, invoked with lake env bash replay.sh.
set -euo pipefail
cd "$(dirname "$0")"
out="$(mktemp -d)"
trap 'rm -rf "$out"' EXIT
mkdir -p "$out/IndexOne"
export LEAN_PATH="$out:${LEAN_PATH:-}"
lean --version
while read -r src; do
  echo "Checking $src"
  lean -o "$out/${src%.lean}.olean" "$src"
done < order.txt
lean Audit.lean
