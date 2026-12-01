#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"

echo "== verify.py (-O) =="
uv run --no-project --with z3-solver --with networkx python -O verify.py

echo "== signed.py (-O) =="
uv run --no-project python -O signed.py

echo "== check_lp.py (-O) =="
uv run --no-project --with z3-solver --with networkx python -O check_lp.py

echo "== challenges.py (-O) =="
uv run --no-project --with z3-solver --with networkx python -O challenges.py

echo "== random_e2e.py (-O) =="
uv run --no-project --with z3-solver --with networkx python -O random_e2e.py

echo "== hub_stress.py (-O) =="
uv run --no-project --with z3-solver --with networkx --with numpy python -O hub_stress.py

echo ""
echo "ALL CHECKS PASSED"
