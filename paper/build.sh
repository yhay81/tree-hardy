#!/bin/sh
set -eu
cd "$(dirname "$0")"

latexmk -pdf -halt-on-error -interaction=nonstopmode main.tex jlc.tex jsl.tex
cp main.pdf tree-hardy.pdf
# Keep a single TeX entry point and only the dependencies of the preprint.
export COPYFILE_DISABLE=1
tar -czf arxiv-submission.tar.gz main.tex preamble.tex macros.tex abstract.tex \
    sec01-intro.tex sec02-prelim.tex sec03-norm.tex sec04-upper.tex \
    sec05-lower.tex sec06-window.tex sec07-fdw.tex sec08-formal.tex refs.tex
