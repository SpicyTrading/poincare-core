#!/bin/bash
# Counts constructs that could bypass or weaken Lean's kernel check. Expected: every count is 0.
cd "$(dirname "$0")/.."
for p in '^\s*axiom ' '\bsorry\b' '\badmit\b' '\bunsafe\b' 'implemented_by' '@\[extern' 'skipKernelTC' 'native_decide' 'decide \+kernel' 'Lean\.ofReduceBool' 'set_option debug' '\bopaque\b'; do
  printf '%-22s %s\n' "$p" "$(grep -rP "$p" PoincareCore PoincareCore.lean | wc -l)"
done
