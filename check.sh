#!/bin/sh
set -eu
cd -- "$(dirname -- "$0")"
LEAN="${LEAN:-lean}"
"$LEAN" --version
audit="$(mktemp ./lean-audit.XXXXXX)"
trap 'rm -f "$audit"' EXIT HUP INT TERM
for f in lean/*.lean; do
  test -f "$f"
  if ! "$LEAN" -DwarningAsError=true "$f" >>"$audit" 2>&1; then
    cat "$audit"
    exit 1
  fi
done
cat "$audit"
python3 -B - "$audit" <<'VERIFY_AXIOMS'
from pathlib import Path
import re
import sys
report = Path(sys.argv[1]).read_text()
assert not re.search(r'(warning:|error:|sorryAx)', report), report
names = re.findall(r"^'ReceiverInterference\.([^']+)' depends on axioms: \[(.*)\]$", report, re.M)
assert len(names) == 10 and len({name for name, _ in names}) == 10, names
known = {"propext", "Classical.choice", "Quot.sound"}
assert all(set(value.split(", ")) <= known for _, value in names), names
print("10 transitive audit entries checked; only standard axioms.")
VERIFY_AXIOMS
python3 -B tests/check_rounding.py
