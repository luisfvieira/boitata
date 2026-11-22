# Especificação do MiniSol (LaTeX).
#   make        gera minisol.pdf
#   make clean  remove os artefatos

minisol.pdf: $(wildcard *.tex)
	latexmk -pdf -interaction=nonstopmode -halt-on-error minisol.tex

.PHONY: clean
clean:
	latexmk -C minisol.tex
