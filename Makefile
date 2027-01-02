export PATH := $(HOME)/.cargo/bin:$(PATH)

ORACLE_VERSION := $(shell cat tools/python-oracle-version)
PHP_CLI ?= php
PHP_INVENTORY := $(addprefix crates/seedbed_php/grammar/,symbols.tsv productions.tsv NOTICE)
PHP_RULES := lean/Spec/PHP/Full/Rules.lean $(addprefix crates/seedbed_php/src/,projection.rs keywords.rs operators.rs)
LOCAL_PYTHON := $(wildcard .tools/python/cpython-$(ORACLE_VERSION)-*/bin/python3.14)
PYTHON := $(firstword $(LOCAL_PYTHON) python3.14)

PINNED := $(shell sed -n 's/^channel = "\(.*\)"/\1/p' rust-toolchain.toml)
AENEAS_TAG := nightly-2026.12.11-0a8562f
AENEAS := .tools/aeneas
CSS_GENERATED := crates/seedbed_css/src/selectors/pseudos.rs
TS_LAYOUTS := $(PYTHON) -B tools/typescript/check_layouts/generate.py
TS_CHOICES := $(PYTHON) -B -m tools.typescript.check_choices.generate
TS_GRAMMAR := $(addprefix crates/seedbed_typescript/grammar/,manifest.tsv results.tsv sources.tsv implementations.tsv theorems.txt pending_spec.txt pending_functions.txt pending_proofs.txt)
TS_GENERATED := $(TS_GRAMMAR) crates/seedbed_typescript/src/scanner/unicode.rs \
                crates/seedbed_typescript/src/check/regex/property_data.rs \
                crates/seedbed_typescript/src/parser/rule.rs \
                crates/seedbed_typescript/src/parser/recursive.rs \
                lean/Proofs/TypeScript/Parser/DriverEntries.lean lean/Proofs/TypeScript/RecursiveCoverage.lean \
                crates/seedbed_typescript/src/scanner/punctuators.rs \
                crates/seedbed_typescript/src/scanner/words.rs crates/seedbed_typescript/src/name_role.rs \
                crates/seedbed_typescript/src/token.rs crates/seedbed_typescript/examples/ts_scan.rs
RUST_GENERATED := crates/seedbed_rust/src/unicode/tables.rs
GENERATED := crates/seedbed_python/src/lexer/xid.rs crates/seedbed_python/src/tree.rs \
	crates/seedbed_python/src/check/unicode.rs rattle/python/src/check/unicode.rt \
	crates/seedbed_python/src/parser/dispatch.rs crates/seedbed_python/examples/tree/fields.rs \
	crates/seedbed_python_ast/src/children.rs crates/seedbed_python_ast/src/node_type.rs \
	lean/Spec/Grammar.lean rattle/python/src/lexer/xid.rt rattle/python/specs/XidData.antt rattle/python/src/tree.rt \
	rattle/python/src/parser/dispatch.rt rattle/python/examples/tree/fields.rt rattle/python/specs/PythonGrammar.antt

.PHONY: check toolchain format clippy test core grammar generated tokens ast corpus-tokens corpus-ast release bench bench-baseline bench-compare rules rules-tools rules-corpus rules-graph rules-contracts bench-rules fmt generate tools translate verify
.PHONY: ts-tools ts-oracle ts-inventory ts-grammar ts-generate ts-lexical ts-scan-driver ts-line ts-utf8 ts-unicode ts-words ts-numbers ts-strings ts-punct ts-regex ts-templates ts-jsx ts-goals ts-scan-probes ts-scan
.PHONY: ts-corpus ts-release ts-bench ts-bench-pgo ts-file-kinds ts-projection ts-tree-probes ts-ast ts-checks ts-limits translate-python translate-ts verify-ts verify-ts-translation
.PHONY: js-test262
.PHONY: rust-inventory rust-reference rust-grammar translate-rust verify-rust verify-rust-translation
.PHONY: rust-evidence rust-coverage rust-initial rust-limits rust-words rust-generate
.PHONY: css-generate translate-css verify-css verify-css-translation css-tools css-tokens css-trees css-bench-build css-bench
.PHONY: php-inventory php-reference php-comments php-names php-keywords php-generate php-grammar
.PHONY: php-lookahead php-punct php-casts
.PHONY: translate-php verify-php verify-php-translation

check: toolchain ts-oracle format clippy test core grammar generated ts-line ts-utf8 ts-unicode ts-words ts-numbers ts-strings ts-punct ts-regex ts-templates ts-jsx ts-goals ts-scan-probes ts-scan ts-file-kinds ts-tree-probes ts-ast ts-checks ts-limits tokens ast rules verify
	@echo "all checks passed"

toolchain:
	@test "$$(rustc --version | cut -d' ' -f2)" = "$(PINNED)" || { echo "rustc is not the pinned $(PINNED)"; exit 1; }

format:
	cargo fmt --all --check

clippy:
	cargo clippy --workspace --all-targets --all-features --locked --quiet -- -D warnings
	cargo clippy --workspace --lib --all-features --locked --quiet -- -D warnings \
		-D clippy::cognitive_complexity -D clippy::let_underscore_must_use -D clippy::map_err_ignore \
		-D clippy::or_fun_call -D clippy::string_add -D clippy::string_slice

test: rust-initial
	cargo test --workspace --all-features --locked --quiet
	$(PYTHON) -m unittest discover -s tools/pgo
	PYTHONPATH=tools $(PYTHON) -m unittest discover -s tools/perf
	$(PYTHON) -m unittest discover -s tools/php
	$(PYTHON) -m unittest discover -s tools/rust
	$(PYTHON) -m unittest discover -s tools/typescript
	node tools/typescript/probe_audit.mjs
	node tools/typescript/probe_fixtures.mjs
	node tools/typescript/javascript/probe_test262.mjs
	$(PYTHON) -m unittest discover -s tools -p 'test_*.py'

core:
	$(PYTHON) tools/check_core.py

grammar: ts-grammar rust-grammar php-grammar
	$(PYTHON) tools/check_grammar.py

php-inventory:
	$(PYTHON) tools/php/inventory.py --write "$(PHP_SOURCE)"

php-reference: tools php-grammar
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.PHP.Full.Rules
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE $(PYTHON) tools/php/inventory.py --compare "$(PHP_SOURCE)"

php-comments: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.PHP.Full.Comments
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE bash -o pipefail -c \
		'"$$1" -n -dshort_open_tag=0 -ddisplay_errors=stderr tools/php/comments.php | \
		(cd lean && lake env lean -DwarningAsError=true --run ../tools/php/Comments.lean)' _ "$(PHP_CLI)"

php-names: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.PHP.Full.Names
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE bash -o pipefail -c \
		'"$$1" -n -dshort_open_tag=0 -ddisplay_errors=stderr tools/php/names.php | \
		cargo run --quiet --locked -p seedbed_php --example php_names | \
		(cd lean && lake env lean -DwarningAsError=true --run ../tools/php/Names.lean)' _ "$(PHP_CLI)"

php-keywords: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.PHP.Full.KeywordKey
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE bash -o pipefail -c \
		'"$$1" -n -dshort_open_tag=0 -ddisplay_errors=stderr tools/php/keywords.php | \
		cargo run --quiet --locked -p seedbed_php --example php_names -- --keywords | \
		(cd lean && lake env lean -DwarningAsError=true --run ../tools/php/Keywords.lean)' _ "$(PHP_CLI)"

php-lookahead: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.PHP.Full.Words
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE bash -o pipefail -c \
		'"$$1" -n -dshort_open_tag=0 -ddisplay_errors=stderr tools/php/lookahead.php | \
		cargo run --quiet --locked -p seedbed_php --example php_names -- --lookahead | \
		(cd lean && lake env lean -DwarningAsError=true --run ../tools/php/Lookahead.lean)' _ "$(PHP_CLI)"

php-punct: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.PHP.Full.Punctuation
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE bash -o pipefail -c \
		'"$$1" -n -dshort_open_tag=0 -ddisplay_errors=stderr tools/php/punctuation.php | \
		cargo run --quiet --locked -p seedbed_php --example php_punct | \
		(cd lean && lake env lean -DwarningAsError=true --run ../tools/php/Punctuation.lean)' _ "$(PHP_CLI)"

php-casts: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.PHP.Full.Casts
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE bash -o pipefail -c \
		'"$$1" -n -dshort_open_tag=0 -ddisplay_errors=stderr tools/php/casts.php | \
		cargo run --quiet --locked -p seedbed_php --example php_punct -- --casts | \
		(cd lean && lake env lean -DwarningAsError=true --run ../tools/php/Casts.lean)' _ "$(PHP_CLI)"

php-generate:
	$(PYTHON) tools/php/grammar.py --write

php-grammar:
	git ls-files --error-unmatch -- $(PHP_INVENTORY) $(PHP_RULES)
	git diff --exit-code -- $(PHP_INVENTORY) $(PHP_RULES)
	$(PYTHON) tools/php/inventory.py
	$(PYTHON) tools/php/grammar.py
	$(PYTHON) tools/typescript/check_imports.py --language PHP

generate: ts-generate php-generate css-generate rust-generate
	$(PYTHON) tools/gen_xid.py
	$(PYTHON) tools/gen_unicode_names.py
	$(PYTHON) tools/gen_tree.py
	$(PYTHON) tools/gen_dispatch.py
	$(PYTHON) tools/gen_lean_grammar.py
	$(PYTHON) tools/gen_rattle.py

generated: generate
	git diff --exit-code -- $(RUST_GENERATED)
	git ls-files --error-unmatch -- $(RUST_GENERATED)
	git diff --exit-code -- $(CSS_GENERATED)
	git ls-files --error-unmatch -- $(CSS_GENERATED)
	git diff --exit-code -- $(PHP_RULES)
	git ls-files --error-unmatch -- $(PHP_RULES)
	$(TS_LAYOUTS) --index
	$(TS_CHOICES) --index
	git diff --exit-code -- $(TS_GENERATED)
	git ls-files --error-unmatch -- $(TS_GENERATED)
	$(PYTHON) tools/gen_parser_frames.py --check
	$(PYTHON) tools/gen_parser_sizes.py --check
	git diff --exit-code -- $(GENERATED)
	git ls-files --error-unmatch -- $(GENERATED)

tokens:
	cargo build --quiet --locked --package seedbed_python --example tokens
	$(PYTHON) tools/diff_tokens.py

ast:
	cargo build --quiet --locked --package seedbed_python --example tree
	$(PYTHON) tools/diff_ast.py $(if $(ONLY),--only $(ONLY))

corpus-tokens:
	cargo build --quiet --locked --package seedbed_python --example tokens
	$(PYTHON) tools/corpus_tokens.py

js-test262:
	@test -n "$(TEST262)" || { echo "set TEST262 to a clean test262 checkout"; exit 1; }
	cargo build --quiet --locked --release --package seedbed_typescript --example ts_scan
	node tools/typescript/javascript/test262.mjs "$(TEST262)" "$(JS_REPORT)"

ts-corpus:
	@test -n "$(TS_CORPUS)" || { echo "set TS_CORPUS to a folder of TypeScript files"; exit 1; }
	cargo build --quiet --locked --release --package seedbed_typescript --example ts_corpus
	cargo build --quiet --locked --package seedbed_typescript --example ts_scan
	node tools/typescript/corpus.mjs $(TS_CORPUS)

ts-release: toolchain
	$(PYTHON) -m tools.typescript.profile_build

ts-bench-pgo: ts-release
	@test -n "$(TS_CORPUS)" || { echo "set TS_CORPUS to a folder of TypeScript files"; exit 1; }
	TS_BENCH_DRIVER="target/ts-pgo/$$(rustc --print host-tuple)/release/examples/ts_corpus" node tools/typescript/bench.mjs $(TS_CORPUS)

ts-bench:
	@test -n "$(TS_CORPUS)" || { echo "set TS_CORPUS to a folder of TypeScript files"; exit 1; }
	cargo build --quiet --locked --release --package seedbed_typescript --example ts_corpus
	TS_BENCH_DRIVER=target/release/examples/ts_corpus node tools/typescript/bench.mjs $(TS_CORPUS)

corpus-ast:
	cargo build --quiet --locked --package seedbed_python --example tree
	$(PYTHON) tools/corpus_ast.py

RUFF = .tools/rules-venv/bin/ruff
RUFF_ONLY = $(if $(ONLY),$(shell awk -F '\t' -v only='$(ONLY)' '($$1 == only || $$2 == "ruff " only) && $$2 ~ /^ruff /' crates/seedbed_rules/inventory.tsv))
HOUSE_ONLY = $(if $(ONLY),$(if $(RUFF_ONLY),,house))

rules: | $(RUFF)
	cargo test --quiet --locked --package seedbed_rules
	cargo build --quiet --locked --package seedbed_cli --bin seedbed --example corpus
	$(PYTHON) tools/rules/check_rules.py
	$(if $(HOUSE_ONLY),,$(PYTHON) tools/rules/diff_ruff.py $(if $(ONLY),--only $(ONLY)))

$(RUFF):
	$(MAKE) rules-tools

rules-tools:
	$(PYTHON) -m venv --clear .tools/rules-venv
	.tools/rules-venv/bin/python -m pip install --quiet --disable-pip-version-check --require-hashes --only-binary :all: --requirement tools/rules/requirements.txt

rules-graph:
	cargo build --quiet --locked --package seedbed_project --example imports
	$(PYTHON) tools/rules/diff_graph.py

rules-contracts:
	cargo build --quiet --locked --package seedbed_cli --bin seedbed
	$(PYTHON) tools/rules/diff_contracts.py

rules-corpus: $(if $(ONLY),,rules-graph) $(if $(filter-out import-contracts,$(ONLY)),,rules-contracts) | $(RUFF)
	cargo build --quiet --locked --package seedbed_cli --bin seedbed --example corpus
	$(if $(RUFF_ONLY),,$(PYTHON) tools/rules/diff_house.py $(if $(ONLY),--only $(ONLY)))
	$(if $(HOUSE_ONLY),,$(PYTHON) tools/rules/diff_ruff.py --corpus $(if $(ONLY),--only $(ONLY)))
	$(if $(RUFF_ONLY),,cargo test --quiet --locked --package seedbed_python_ast --test reachable -- --ignored)

release: toolchain
	$(PYTHON) tools/pgo/build.py

PGO_BENCH = target/pgo/$$(rustc --print host-tuple)/release/examples/bench

bench: release
	$(PYTHON) tools/bench.py --binary "$(PGO_BENCH)"

bench-compare: toolchain
	@test -f "$(BASELINE)" && test -x "$(BASELINE)" || { echo "set BASELINE to the reference bench executable"; exit 1; }
	@test ! "$(BASELINE)" -ef "$(PGO_BENCH)" || { echo "save the baseline outside the candidate build"; exit 1; }
	$(MAKE) release
	PYTHONPATH=tools $(PYTHON) tools/perf/compare.py "$(BASELINE)" "$(PGO_BENCH)" $(if $(filter 1,$(DHAT)),--dhat)

bench-baseline:
	cargo build --quiet --release --locked --package seedbed_python --example bench
	$(PYTHON) tools/bench.py

bench-rules:
	cargo build --quiet --release --locked --package seedbed_cli --bin seedbed
	$(PYTHON) tools/rules/bench.py

fmt:
	cargo fmt --all

tools:
	tools/install_aeneas.sh $(AENEAS_TAG) $(AENEAS)

ts-tools:
	cd tools/typescript && npm ci --ignore-scripts --no-audit --no-fund --engine-strict

ts-oracle:
	@test -f tools/typescript/node_modules/typescript/lib/typescript.js || { echo "run make ts-tools first"; exit 1; }
	node tools/typescript/probes.mjs

ts-inventory: tools
	$(PYTHON) tools/typescript/check_imports.py
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Proofs.TypeScript.RecursiveObligations Spec.TypeScript.Grammar Spec.TypeScript.Full.Grammar Spec.TypeScript.Full.FileBodies Spec.TypeScript.Lexical.Bodies Spec.TypeScript.Lexical.Projection Spec.TypeScript.Checks Spec.TypeScript.Full.CheckRegistry Spec.TypeScript.Full.CheckIndexed \
		Spec.TypeScript.Full.ModifierEval Spec.TypeScript.Full.TypeKeywordEval Spec.TypeScript.Full.Operator \
		Spec.TypeScript.Full.CheckChoiceFields

ts-generate: ts-inventory ts-lexical
	$(TS_LAYOUTS) --write
	$(TS_CHOICES) --write
	node tools/typescript/audit.mjs --write
	node tools/typescript/gen_tokens.mjs
	node tools/typescript/gen_punctuation.mjs
	node tools/typescript/gen_unicode.mjs
	node tools/typescript/gen_words.mjs
	node tools/typescript/gen_properties.mjs

ts-grammar: ts-inventory
	$(TS_LAYOUTS) --check
	$(TS_CHOICES) --check
	node tools/typescript/audit.mjs
	$(PYTHON) tools/typescript/coverage.py
	test -s lean/Proofs/TypeScript/Coverage.lean

ts-lexical: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.TypeScript.Lexical.Scan Spec.TypeScript.NameRole Spec.TypeScript.Lexical.WordKey Spec.TypeScript.Lexical.NumericLiteral \
		Spec.TypeScript.Lexical.StringFlags Spec.TypeScript.Lexical.StringSpans Spec.TypeScript.Lexical.StringReplay \
		Spec.TypeScript.Lexical.Punctuator Spec.TypeScript.Lexical.RegexpLiteralValid \
		Spec.TypeScript.Lexical.TemplatePiece Spec.TypeScript.Lexical.TemplateReplay \
		Spec.TypeScript.Lexical.JsxText Spec.TypeScript.Lexical.JsxAttributeString

ts-punct: ts-lexical ts-scan-driver
	node tools/typescript/compare_punctuation.mjs

ts-regex: ts-lexical ts-scan-driver
	node tools/typescript/compare_regex.mjs

ts-templates: ts-lexical ts-scan-driver
	node tools/typescript/compare_templates.mjs

ts-jsx: ts-lexical ts-scan-driver
	node tools/typescript/compare_jsx.mjs

ts-words: ts-lexical ts-scan-driver
	node tools/typescript/compare_words.mjs

ts-numbers: ts-lexical ts-scan-driver
	node tools/typescript/compare_digits.mjs
	node tools/typescript/compare_prefixed.mjs
	node tools/typescript/compare_decimal.mjs
	node tools/typescript/compare_numbers.mjs

ts-strings: ts-lexical ts-scan-driver
	node tools/typescript/compare_strings.mjs

ts-unicode: ts-lexical ts-scan-driver
	node tools/typescript/compare_unicode.mjs
	node tools/typescript/compare_units.mjs

ts-scan-driver:
	cargo build --quiet --locked --package seedbed_typescript --example ts_scan

ts-goals: ts-lexical ts-scan-driver
	node tools/typescript/compare_goals.mjs

ts-scan-probes: ts-lexical ts-scan-driver
	node tools/typescript/compare_scan.mjs

ts-scan: ts-lexical ts-scan-driver
	node tools/typescript/compare_scan.mjs --fixtures

ts-file-kinds: tools ts-scan-driver
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.TypeScript.Await
	node tools/typescript/compare_file_kinds.mjs
	node tools/typescript/compare_await.mjs

ts-projection: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.TypeScript.Checked Spec.TypeScript.Full.TerminatorStep Spec.TypeScript.Lexical.Projection Spec.TypeScript.Lexical.Replay

ts-tree-probes: ts-projection ts-scan-driver
	node tools/typescript/probe_tree.mjs
	node tools/typescript/compare_terminators.mjs
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.TypeScript.Full.TreeExamples Spec.TypeScript.Full.ModuleIndicator Spec.TypeScript.Full.SourceFile Spec.TypeScript.Full.FileBodies Spec.TypeScript.Full.Checks \
		Spec.TypeScript.Full.CheckSuite Spec.TypeScript.Full.PragmaFile Spec.TypeScript.Full.DriverRun \
		Spec.TypeScript.Lexical.LiteralProjection Spec.TypeScript.Lexical.TemplateProjection
	node tools/typescript/probe_full_tree.mjs

ts-ast: ts-projection ts-grammar ts-scan-driver
	node tools/typescript/compare_tree.mjs

ts-checks: ts-projection ts-grammar ts-scan-driver
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.TypeScript.Full.CheckRoles
	node tools/typescript/compare_checks.mjs

ts-limits: ts-projection ts-grammar ts-scan-driver
	node tools/typescript/compare_limits.mjs

ts-line: ts-lexical ts-scan-driver
	node tools/typescript/compare_line.mjs

ts-utf8: ts-lexical ts-projection ts-scan-driver
	$(PYTHON) tools/typescript/compare_utf8.py

translate: translate-python translate-ts translate-rust translate-css translate-php

translate-php: tools php-generate
	mkdir -p lean/llbc
	cd crates/seedbed_php && ../../$(AENEAS)/charon cargo --preset=aeneas --dest-file ../../lean/llbc/seedbed_php.llbc
	rm -rf lean/SeedbedPHP
	$(AENEAS)/aeneas -backend lean lean/llbc/seedbed_php.llbc -dest lean -subdir SeedbedPHP -split-files -loops-to-rec -max-heartbeats 3000000

define check_php_translation
	git diff --exit-code -- $(PHP_RULES)
	git ls-files --error-unmatch -- lean/SeedbedPHP/Types.lean lean/SeedbedPHP/Funs.lean
	git diff --exit-code -- lean/SeedbedPHP
	test -z "$$(git ls-files --others -- lean/SeedbedPHP)"
endef

verify-php-translation: php-grammar
	$(check_php_translation)
	$(MAKE) translate-php
	$(check_php_translation)
	! grep -rnE '\b(sorry|axiom|admit|native_decide)\b' lean/SeedbedPHP
	test -s lean/Proofs/PHP/Coverage.lean

verify-php: verify-php-translation
	! grep -rnE '\b(sorry|axiom|admit|native_decide|omega)\b|set_option|--|/-' lean/Proofs/PHP lean/Spec/PHP
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail SeedbedPHP $$(find Spec/PHP Proofs/PHP -name '*.lean')

css-tools:
	cd tools/css && npm ci --ignore-scripts --no-audit --no-fund --engine-strict

css-tokens css-trees:
	@test -f tools/css/node_modules/@csstools/css-tokenizer/package.json || { echo "run make css-tools first"; exit 1; }
	cargo build --locked --quiet --package seedbed_css --example css_tokens
	node tools/css/tokens.mjs target/debug/examples/css_tokens $(if $(filter css-trees,$@),--trees)

css-bench-build:
	cargo build --locked --release --package seedbed_css --example css_bench
	node tools/css/bench.mjs target/release/examples/css_bench --preflight

css-bench:
	node tools/css/bench.mjs target/release/examples/css_bench

css-generate: tools
	$(PYTHON) tools/typescript/check_imports.py --language CSS
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.CSS.Selector.Key
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake env lean -DwarningAsError=true --run ../tools/css/Pseudos.lean

translate-css: css-generate
	mkdir -p lean/llbc
	cd crates/seedbed_css && ../../$(AENEAS)/charon cargo --preset=aeneas --dest-file ../../lean/llbc/seedbed_css.llbc
	rm -rf lean/SeedbedCSS
	$(AENEAS)/aeneas -backend lean lean/llbc/seedbed_css.llbc -dest lean -subdir SeedbedCSS -split-files -loops-to-rec -max-heartbeats 3000000

define check_css_translation
	git diff --exit-code -- $(CSS_GENERATED)
	git ls-files --error-unmatch -- $(CSS_GENERATED)
	git diff --exit-code -- lean/SeedbedCSS
	test -z "$$(git ls-files --others -- lean/SeedbedCSS)"
endef

verify-css-translation:
	$(PYTHON) tools/typescript/check_imports.py --language CSS
	git ls-files --error-unmatch -- lean/Proofs/CSS/Coverage.lean
	test -s lean/Proofs/CSS/Coverage.lean
	$(check_css_translation)
	$(MAKE) translate-css
	$(check_css_translation)
	! grep -rnE '\b(sorry|axiom|admit|native_decide)\b' lean/SeedbedCSS

verify-css: verify-css-translation
	! grep -rnE '\b(sorry|axiom|admit|native_decide|omega)\b|set_option|--|/-' lean/Proofs/CSS lean/Spec/CSS
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail SeedbedCSS $$(find Spec/CSS Proofs/CSS -name '*.lean')

rust-initial: toolchain
	cargo build --locked --quiet -p seedbed_rust --example rust_initial
	$(PYTHON) tools/rust/initial.py

rust-limits: toolchain tools
	cargo build --locked --quiet -p seedbed_rust --example rust_initial
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.Rust.Function
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE $(PYTHON) tools/rust/limits.py

rust-words: toolchain tools
	cargo build --locked --quiet -p seedbed_rust --example rust_words
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.Rust.Lifetime
	env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE $(PYTHON) tools/rust/words.py

rust-inventory:
	$(PYTHON) tools/rust/reference.py --write

rust-reference:
	$(PYTHON) tools/rust/reference.py --compare

rust-evidence: tools
	$(PYTHON) tools/typescript/check_imports.py --language Rust
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Proofs.Rust.Coverage

rust-coverage: rust-evidence
	$(PYTHON) tools/rust/ledger.py --write

rust-grammar: rust-evidence
	git ls-files --error-unmatch -- crates/seedbed_rust/grammar/sources.tsv
	git ls-files --error-unmatch -- crates/seedbed_rust/grammar/coverage.tsv
	git diff --exit-code -- crates/seedbed_rust/grammar/sources.tsv crates/seedbed_rust/grammar/coverage.tsv
	$(PYTHON) tools/rust/reference.py
	$(PYTHON) tools/rust/ledger.py

rust-generate: tools
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail Spec.Rust.Unicode
	mkdir -p crates/seedbed_rust/src/unicode
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake env lean -DwarningAsError=true --run ../tools/rust/Unicode.lean

translate-rust: rust-generate
	mkdir -p lean/llbc
	cd crates/seedbed_rust && ../../$(AENEAS)/charon cargo --preset=aeneas --dest-file ../../lean/llbc/seedbed_rust.llbc
	rm -rf lean/SeedbedRust
	$(AENEAS)/aeneas -backend lean lean/llbc/seedbed_rust.llbc -dest lean -subdir SeedbedRust -split-files -loops-to-rec -max-heartbeats 3000000

define check_rust_translation
	git ls-files --error-unmatch -- $(RUST_GENERATED)
	git diff --exit-code -- $(RUST_GENERATED)
	git diff --exit-code -- lean/SeedbedRust
	test -z "$$(git ls-files --others -- lean/SeedbedRust)"
endef

verify-rust-translation: rust-limits rust-words
	$(check_rust_translation)
	$(MAKE) translate-rust
	$(check_rust_translation)
	! grep -rnE '\b(sorry|axiom|admit|native_decide)\b' lean/SeedbedRust
	test -s lean/Proofs/Rust/Coverage.lean

verify-rust: rust-grammar verify-rust-translation
	! grep -rnE '\b(sorry|axiom|admit|native_decide|omega)\b|set_option|--|/-' lean/Proofs/Rust lean/Spec/Rust
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail SeedbedRust $$(find Spec/Rust Proofs/Rust -name '*.lean')

translate-python: tools
	mkdir -p lean/llbc
	cd crates/seedbed_python && ../../$(AENEAS)/charon cargo --preset=aeneas --dest-file ../../lean/llbc/seedbed_python.llbc
	rm -rf lean/SeedbedPython
	$(AENEAS)/aeneas -backend lean lean/llbc/seedbed_python.llbc -dest lean/SeedbedPython -split-files -loops-to-rec -max-heartbeats 3000000

translate-ts: tools
	mkdir -p lean/llbc
	cd crates/seedbed_typescript && ../../$(AENEAS)/charon cargo --preset=aeneas --dest-file ../../lean/llbc/seedbed_typescript.llbc
	rm -rf lean/SeedbedTypeScript
	$(AENEAS)/aeneas -backend lean lean/llbc/seedbed_typescript.llbc -dest lean -subdir SeedbedTypeScript -split-files -loops-to-rec -max-heartbeats 3000000

define check_ts_translation
	git diff --exit-code -- lean/SeedbedTypeScript
	test -z "$$(git ls-files --others --exclude-standard -- lean/SeedbedTypeScript)"
endef

verify-ts-translation:
	$(check_ts_translation)
	$(MAKE) translate-ts
	$(check_ts_translation)
	! grep -rnE '\b(sorry|axiom|admit|native_decide)\b' lean/SeedbedTypeScript

verify-ts: ts-grammar verify-ts-translation
	! grep -rnE '\b(sorry|axiom|admit|native_decide|omega)\b|set_option|--|/-' lean/Proofs/TypeScript lean/Spec/TypeScript
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail SeedbedTypeScript $$(find Spec/TypeScript Proofs/TypeScript -name '*.lean')

verify: ts-grammar rust-grammar translate-python verify-ts-translation verify-rust-translation verify-css-translation verify-php-translation
	git diff --exit-code -- lean/SeedbedPython
	test -z "$$(git ls-files --others --exclude-standard -- lean/SeedbedPython)"
	! grep -rnE '\b(sorry|axiom|admit|native_decide)\b' lean/Proofs lean/Spec lean/SeedbedPython
	! grep -rnE '\bomega\b|set_option|--|/-' lean/Proofs lean/Spec
	cd lean && env -u GIT_DIR -u GIT_INDEX_FILE -u GIT_WORK_TREE lake build --wfail
