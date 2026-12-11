#!/usr/bin/env bash
set -euo pipefail
tag="$1"
dest="$2"
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) asset="aeneas-macos-aarch64.tar.gz" ;;
    Linux-x86_64) asset="aeneas-linux-x86_64.tar.gz" ;;
    Linux-aarch64) asset="aeneas-linux-aarch64.tar.gz" ;;
    *) echo "no prebuilt Aeneas for this platform"; exit 1 ;;
esac
if [ -f "$dest/.tag" ] && [ "$(cat "$dest/.tag")" = "$tag" ]; then
    exit 0
fi
rm -rf "$dest"
mkdir -p "$dest"
curl -fsSL "https://github.com/AeneasVerif/aeneas/releases/download/$tag/$asset" | tar -xz -C "$dest"
echo "$tag" > "$dest/.tag"
