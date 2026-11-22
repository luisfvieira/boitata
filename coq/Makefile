# Build das provas e extração para Haskell.
#   make        compila os .v e gera hs/solpbt-core/extracted/Extracted.hs
#   make qc     roda os testes QuickChick de coq/qc/
#   make clean  remove artefatos (inclusive o código extraído)

ROCQ ?= rocq
EXTRACTED_DIR := ../hs/solpbt-core/extracted
QC_FILES := $(wildcard qc/*.v)

.PHONY: all qc clean

all: Makefile.coq | $(EXTRACTED_DIR)
	@# Extract.vo pode estar atualizado mesmo sem o arquivo extraído (clone novo, clean parcial).
	@test -f $(EXTRACTED_DIR)/Extracted.hs || rm -f Extract.vo
	$(MAKE) -f Makefile.coq

Makefile.coq: _CoqProject
	$(ROCQ) makefile -f _CoqProject -o Makefile.coq

$(EXTRACTED_DIR):
	mkdir -p $@

qc: all
	@set -e; for f in $(QC_FILES); do \
	  echo "== QuickChick: $$f"; \
	  $(ROCQ) compile -Q . SolPbt $$f > qc.log 2>&1 || { cat qc.log; exit 1; }; \
	  cat qc.log; \
	  if grep -q 'Failed' qc.log || ! grep -q '+++ Passed' qc.log; then exit 1; fi; \
	done

clean:
	if [ -f Makefile.coq ]; then $(MAKE) -f Makefile.coq cleanall; fi
	rm -f Makefile.coq Makefile.coq.conf .Makefile.coq.d qc.log
	rm -f qc/*.vo qc/*.vok qc/*.vos qc/*.glob qc/.*.aux
	rm -rf $(EXTRACTED_DIR)
