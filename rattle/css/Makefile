BAZEL ?= bazel
BAZEL_FLAGS ?=
BIN := ../bazel-bin/css

.PHONY: build check bench

build:
	cd .. && $(BAZEL) build $(BAZEL_FLAGS) //css:tokens //css:tree //css:bench

check: build
	cd .. && $(BAZEL) test $(BAZEL_FLAGS) //css:unit --test_output=errors
	$(BIN)/tokens fixtures/style.css >/dev/null
	$(BIN)/tree fixtures/style.css >/dev/null

bench: build
	printf '%s\n' fixtures/*.css | $(BIN)/bench
