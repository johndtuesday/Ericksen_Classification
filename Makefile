PYTHON ?= python3
JOBS ?= 2

.PHONY: paper check verify-smoke verify-certificates verify-full lean lean-j lean-joint manifest

paper:
	$(PYTHON) verification/render_tables.py --check
	$(PYTHON) paper/build.py

check:
	$(PYTHON) verification/render_tables.py --check
	$(PYTHON) paper/check.py
	$(PYTHON) verification/check_release.py
	$(PYTHON) lean/scripts/check_sources.py

verify-smoke:
	$(PYTHON) verification/run.py --smoke --jobs $(JOBS)

verify-certificates:
	$(PYTHON) verification/run.py --certificates --jobs $(JOBS)

verify-full:
	$(PYTHON) verification/run.py --full --jobs $(JOBS)
	$(PYTHON) verification/check_release.py --report verification-output

lean:
	cd lean && bash scripts/check.sh

lean-j:
	cd lean-appendix-j && bash check.sh

lean-joint:
	cd lean && lake build Ericksen
	cd lean-appendix-j && bash integration/check.sh

manifest:
	sha256sum --check --quiet SHA256SUMS
