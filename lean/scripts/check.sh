#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
python3 scripts/check_sources.py
lake build
lake env lean tests/Classification.lean
lake env lean tests/Route.lean
lake env lean Audit.lean
python3 scripts/test_audit.py
