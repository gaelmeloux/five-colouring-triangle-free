#!/usr/bin/env bash
# Regenerates certification/CERTIFICATION.tex from CERTIFICATION.md (pandoc) and, if Tectonic is
# installed, CERTIFICATION.pdf. CERTIFICATION.md is the source of truth.
#   scripts/build-certificate.sh
set -euo pipefail
cd "$(dirname "${BASH_SOURCE[0]}")/../certification"
pandoc CERTIFICATION.md -s -o CERTIFICATION.tex \
  --from markdown-smart --pdf-engine=xelatex \
  -V documentclass=article -V fontsize=10pt -V geometry:margin=2cm \
  -V monofont="DejaVuSansMono.ttf" \
  -V monofontoptions="Scale=0.82,BoldFont=DejaVuSansMono-Bold.ttf,ItalicFont=DejaVuSansMono-Oblique.ttf" -V colorlinks=true -V linkcolor=blue -V urlcolor=blue \
  -V header-includes='\usepackage{fvextra}\DefineVerbatimEnvironment{Highlighting}{Verbatim}{breaklines,breakanywhere,commandchars=\\\{\}}\renewcommand{\arraystretch}{1.15}' \
  --lua-filter=../scripts/breakable-code.lua --toc -V toc-depth=1
if command -v tectonic >/dev/null; then
  tectonic --bundle https://relay.fullyjustified.net/default_bundle_v33.tar CERTIFICATION.tex
fi
