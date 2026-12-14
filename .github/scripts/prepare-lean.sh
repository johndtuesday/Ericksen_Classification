#!/usr/bin/env bash
# For a fresh GitHub-hosted Linux x86_64 runner, invoked from the checkout root.
set -euo pipefail
case "$1" in
  lean|lean-appendix-j|joint) project=$1 ;;
  *) echo "Expected lean, lean-appendix-j, or joint" >&2; exit 2 ;;
esac
make manifest
cmp lean/lean-toolchain lean-appendix-j/lean-toolchain
# The final job shares one dependency tree to conserve disk space. Reject drift.
python3 - <<'PY'
import json
from pathlib import Path

def dependencies(project):
    manifest = json.loads((Path(project) / "lake-manifest.json").read_text())
    if manifest["packagesDir"] != ".lake/packages":
        raise SystemExit("Unexpected Lake dependency directory")
    return manifest["packages"]

if dependencies("lean") != dependencies("lean-appendix-j"):
    raise SystemExit("The joint workflow requires matching Lake dependency pins")
PY

cd "$RUNNER_TEMP"
curl --fail --silent --show-error --location --retry 3 \
  https://github.com/leanprover/elan/releases/download/v4.5.0/elan-x86_64-unknown-linux-gnu.tar.gz \
  --output elan.tar.gz
echo '797beeb1244d07a6887942f85b32b5c03339c5a69adbb24ffa6ca747eb6bd5e4  elan.tar.gz' | sha256sum --check
tar -xzf elan.tar.gz elan-init
./elan-init -y --no-modify-path --default-toolchain none
export PATH="$HOME/.elan/bin:$PATH"
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"

cd "$GITHUB_WORKSPACE"
elan toolchain install "$(cat lean/lean-toolchain)"
if [[ $project == joint ]]; then
  (cd lean && lake exe cache get)
  mkdir -p lean-appendix-j/.lake
  ln -s "$GITHUB_WORKSPACE/lean/.lake/packages" lean-appendix-j/.lake/packages
else
  (cd "$project" && lake exe cache get)
fi
df -h "$GITHUB_WORKSPACE"
