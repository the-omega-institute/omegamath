#!/usr/bin/env bash
set -euo pipefail

if [[ ! -x "$HOME/.elan/bin/elan" ]]; then
  curl -fsSL https://github.com/leanprover/elan/releases/download/v4.2.0/elan-x86_64-unknown-linux-gnu.tar.gz \
    -o "$RUNNER_TEMP/elan.tar.gz"
  tar -xzf "$RUNNER_TEMP/elan.tar.gz" -C "$RUNNER_TEMP" elan-init
  "$RUNNER_TEMP/elan-init" -y --default-toolchain none --no-modify-path
fi
export PATH="$HOME/.elan/bin:$PATH"
elan toolchain install "$(cat lean-toolchain)"
lean --version
lake --version
echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
