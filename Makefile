.PHONY: lint test check
lint:
	ruff check --no-cache .
	ruff format --check --no-cache .
	python3 -B lint.py

test:
	python3 -B -m unittest discover -s tests

check: lint test
