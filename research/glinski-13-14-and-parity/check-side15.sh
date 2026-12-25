#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH="$PWD:${LEAN_PATH:?Set LEAN_PATH to the pinned topic environment}"
shasum -a 256 -c SHA256Side15
for name in Target QueenWitnesses MirrorLower Parity RowCertificates FastRows; do
  lean --trust=0 -j 1 -DwarningAsError=true -o "$name.olean" "$name.lean"
done
while IFS= read -r name; do
  lean --trust=0 -j 1 -DwarningAsError=true -o "$name.olean" "$name.lean"
done < modules-Rows15.txt
lean --trust=0 -j 1 -DwarningAsError=true -o Rows15.olean Rows15.lean
leanchecker --verbose Rows15
