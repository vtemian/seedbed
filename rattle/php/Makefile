GRAMMAR ?= zend_language_parser.y

.PHONY: generate generated

generate:
	python3 generate.py "$(GRAMMAR)"

generated:
	python3 generate.py --check "$(GRAMMAR)"
