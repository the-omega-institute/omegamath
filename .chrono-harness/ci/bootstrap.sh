#!/bin/sh
set -eu

# Rustup validates these official archives again during the existing mise install.
mkdir -p "${RUSTUP_HOME:?}/downloads"
for component in cargo rust-std rustc; do
    pin=".chrono-harness/ci/rust-1.100.1-$component.sha256"
    read -r digest archive < "$pin"
    /bin/sh .chrono-harness/ci/launch-hosted.sh download . "$pin" /usr/bin/curl \
        ".chrono-harness/state/rustup-$component.headers" \
        "https://static.rust-lang.org/dist/2026-11-27/$component-1.100.1-x86_64-unknown-linux-gnu.tar.xz"
    ln -f "$archive" "$RUSTUP_HOME/downloads/$digest"
done

CHRONO_PUBLIC_SH_ENTRY=$0 exec /bin/sh .chrono-harness/ci/launch-hosted.sh ci-hosted-setup-v1 .chrono-harness/ci/ubuntu-packages.json
