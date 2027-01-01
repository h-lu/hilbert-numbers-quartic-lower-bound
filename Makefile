PYTHON ?= python3
TEX = pdflatex -no-shell-escape -halt-on-error -file-line-error -recorder -interaction=nonstopmode -output-directory=build

.PHONY: pdf replay bundle verify

pdf:
	mkdir -p build
	$(TEX) paper.tex > build/pdflatex-1.txt || { tail -50 build/pdflatex-1.txt; exit 1; }
	bibtex build/paper
	$(TEX) paper.tex > build/pdflatex-2.txt || { tail -50 build/pdflatex-2.txt; exit 1; }
	$(TEX) paper.tex > build/pdflatex-3.txt || { tail -50 build/pdflatex-3.txt; exit 1; }
	@if grep -E 'LaTeX Warning: (Citation|Reference)|undefined (references|citations)|Rerun to get|Label\(s\) may have changed|multiply defined|Overfull \\[hv]box|Missing character:' build/paper.log; then exit 1; fi
	@if grep -E '^(Warning--|I couldn.t open)' build/paper.blg; then exit 1; fi
	cp build/paper.pdf paper.pdf

replay:
	$(PYTHON) -B -O verification/check.py
	$(PYTHON) -B -O verification/diagnostics.py

bundle: pdf
	$(PYTHON) -B bundle.py

verify:
	sha256sum -c SHA256SUMS
