PYTHON := .venv/bin/python

.PHONY: setup test simulate proofs audit verify certify

setup:
	uv sync

test:
	$(PYTHON) -m pytest simulations verification/differential -q -k "not lean"

simulate:
	mkdir -p output/simulations
	$(PYTHON) simulations/figures.py
	$(PYTHON) simulations/sensitivity.py

proofs:
	cd lean4-proofs && lake exe cache get && lake build

audit:
	mkdir -p output
	$(PYTHON) -m scripts.proof_search.audit -o output/proof-audit.md

verify:
	$(PYTHON) -m pytest verification/differential scripts/priority_flow -q

certify:
	$(PYTHON) -m scripts.priority_flow.certify $(EXPORT)
