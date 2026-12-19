PYTHON := .venv/bin/python

.PHONY: setup test simulate proofs audit verify certify verify-models verify-models-full priority-flow-coverage lean-audit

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
	@if [ -z "$(EXPORT)" ]; then echo "usage: make certify EXPORT=path/to/network.json"; exit 2; fi
	$(PYTHON) -m scripts.priority_flow.certify $(EXPORT)

# The names below are the commands the book prints, so a reader can type them as written.
verify-models:
	$(PYTHON) -m pytest verification/differential/test_model_bc.py -q

verify-models-full: verify-models
	cd lean4-proofs && lake env lean --run tools/CheckModelBC.lean ../verification/models/telecom_provider.json

priority-flow-coverage:
	$(PYTHON) -m scripts.priority_flow.coverage

lean-audit: audit
