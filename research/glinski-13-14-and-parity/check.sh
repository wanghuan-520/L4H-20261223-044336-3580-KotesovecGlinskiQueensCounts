#!/bin/bash
set -euo pipefail
cd -- "$(dirname -- "$0")"
shasum -a 256 -c SHA256SUMS
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
lean --version
core=(Target QueenWitnesses MirrorLower Parity RowCertificates)
branches13=()
branches14=()
while IFS= read -r module; do branches13+=("$module"); done < modules-13.txt
while IFS= read -r module; do branches14+=("$module"); done < modules-Rows14.txt
modules=("${core[@]}" "${branches13[@]}" Lower13 "${branches14[@]}" Rows14)
for module in "${modules[@]}"; do
  echo "Checking $module"
  lean --trust=0 -DwarningAsError=true -o "$module.olean" "$module.lean"
done
leanchecker --verbose QueenWitnesses MirrorLower Parity RowCertificates Lower13 Rows14
for module in "${branches13[@]}" "${branches14[@]}"; do
  leanchecker --verbose "$module"
done
