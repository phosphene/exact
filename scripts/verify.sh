#!/usr/bin/env bash
set -euo pipefail

export ELAN_HOME="${ELAN_HOME:-$HOME/.elan}"
export PATH="$ELAN_HOME/bin:$HOME/.elan/bin:/usr/local/bin:$PATH"

echo "=== [Gate 2/4] Build Exact Library & Tests (-DwarningAsError=true) ==="
lake build Exact Tests

echo "=== [Gates 1, 3, 4] Run Native Lake Test Driver (@[test_driver]) ==="
lake test
