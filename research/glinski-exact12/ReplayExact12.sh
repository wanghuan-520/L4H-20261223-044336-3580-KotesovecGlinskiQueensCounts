#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

# Run in a pinned Lean 4.35.0 environment with the mathlib dependencies on LEAN_PATH.
export LEAN_PATH="$PWD:${LEAN_PATH:?Set LEAN_PATH to the pinned mathlib environment}"
case "$(lean --version)" in
  *'version 4.35.0,'*) ;;
  *) echo 'Expected Lean 4.35.0' >&2; exit 1 ;;
esac
python3 - <<'PY'
from hashlib import sha256
from pathlib import Path
digest = sha256(Path("Target.lean").read_bytes()).hexdigest()
assert digest == "05f1d492d454fb2c1c060993069248759be28f5a803cf094e9578bbe79709643", digest
PY

check() {
  lean --trust=0 -j 1 -DwarningAsError=true -o "$1.olean" "$1.lean"
}

python3 tree12.py
python3 genLanes12.py
python3 emit_lanes12.py
python3 emit_upper12.py
python3 emit_first_six.py
shasum -a 256 -c Generated.sha256 > generated-source-check.log
for module in Target Boards Lines Branch Conflict Partition Cells Law Count Mirror Axes \
  Reject Index12 Cover12 Lanes12 Decode12 Card12 Divide11 Covered12 Certify12 \
  FirstCover12 Valid12 Side12Postprocess; do
  check "$module"
done
python3 build_certificates.py --jobs "${JOBS:-2}" lanes12.list upper{0,1,2,3,4,5}.list
check Exact12
leanchecker --verbose Exact12
