#!/usr/bin/env bash
# Rewrites SHA256SUMS: every file tracked by git except SHA256SUMS itself (stage new files first).
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/.."
sha() { if command -v sha256sum >/dev/null; then sha256sum "$1"; else shasum -a 256 "$1"; fi; }
git ls-files | grep -v '^SHA256SUMS$' | LC_ALL=C sort | while IFS= read -r f; do sha "$f"; done > SHA256SUMS
echo "$(wc -l < SHA256SUMS | tr -d ' ') files"
