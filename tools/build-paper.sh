#!/usr/bin/env bash
set -euo pipefail
project_dir=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/.." && pwd)
cd -- "$project_dir"
if [[ -d /home/lazyinspirit/.cache/research-disclaimer-tex/root/usr/share/texlive/texmf-dist ]]; then
 export TEXMFHOME=/home/lazyinspirit/.cache/research-disclaimer-tex/root/usr/share/texlive/texmf-dist
fi
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=english english/s3-young-boundary-recovery.tex
pdflatex -interaction=nonstopmode -halt-on-error -output-directory=english english/s3-young-boundary-recovery.tex
