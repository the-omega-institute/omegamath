#!/bin/sh
case "$(/usr/bin/uname -sm)" in
    'Linux x86_64') platform=linux-x86_64 digest=8a9f7e6ca2ec5453a021a7a398b8e3d41748de05a2b8ea796995573a1620716a ;;
    'Darwin arm64') platform=macos-aarch64 digest=750f062d92fa5a0adb32c4531e7990a62aed26d504789f3ed4a65c2a36bc8f43 ;;
    *) echo "Unsupported hosted platform" >&2; exit 1 ;;
esac
. .chrono-harness/installer/fetch.sh
run_release_tool host-bootstrap v0.2.2 "chrono-host-bootstrap-$platform" "$digest" "$@"
