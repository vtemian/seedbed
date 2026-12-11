#!/usr/bin/env bash
set -euo pipefail
tag="$1"
dest="$2"
hashes="$(dirname "$0")/aeneas.sha256"
case "$(uname -s)-$(uname -m)" in
    Darwin-arm64) asset="aeneas-macos-aarch64.tar.gz" ;;
    Linux-x86_64) asset="aeneas-linux-x86_64.tar.gz" ;;
    Linux-aarch64) asset="aeneas-linux-aarch64.tar.gz" ;;
    *) echo "no prebuilt Aeneas for this platform" >&2; exit 1 ;;
esac
if [ -f "$dest/.tag" ] && [ "$(cat "$dest/.tag")" = "$tag" ]; then
    exit 0
fi
hash="$(awk -v t="$tag" -v a="$asset" '$1 == t && $2 == a { print $3 }' "$hashes")"
if [ -z "$hash" ]; then
    echo "no pinned SHA-256 for $asset at $tag in $hashes" >&2
    exit 1
fi
mkdir -p "$(dirname "$dest")"
work="$(mktemp -d "$(dirname "$dest")/.aeneas-install.XXXXXX")"
trap 'rm -rf "$work"' EXIT
curl -fsSL -o "$work/$asset" "https://github.com/AeneasVerif/aeneas/releases/download/$tag/$asset"
echo "$hash  $work/$asset" | shasum -a 256 -c -
mkdir "$work/root"
tar -xzf "$work/$asset" -C "$work/root"
rm -rf "$dest"
mv "$work/root" "$dest"
echo "$tag" > "$dest/.tag"
