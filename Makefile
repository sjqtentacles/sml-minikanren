# sml-minikanren build
#
#   make test       build + run tests under MLton (default)
#   make test-poly  build + run tests under Poly/ML
#   make all-tests  run the suite under both compilers
#   make example    build + run the demo
#   make clean      remove build artifacts
#
# Layout B (dependent): own sources live in src/; sml-stream is vendored under
# lib/ and loaded first, in dependency order.

MLTON      ?= mlton
BIN        := bin
STREAMDIR  := lib/github.com/sjqtentacles/sml-stream
TEST_MLB   := test/sources.mlb
SRCS       := $(wildcard $(STREAMDIR)/*.sig $(STREAMDIR)/*.sml) \
              $(wildcard src/*.sig src/*.sml) \
              $(wildcard test/*.sml) \
              $(TEST_MLB) src/minikanren.mlb $(STREAMDIR)/sources.mlb

.PHONY: all test poly test-poly all-tests example clean

all: $(BIN)/test-mlton

$(BIN)/test-mlton: $(SRCS) | $(BIN)
	$(MLTON) -output $@ $(TEST_MLB)

test: $(BIN)/test-mlton
	$(BIN)/test-mlton

poly: $(BIN)/test-poly

$(BIN)/test-poly: $(SRCS) tools/polybuild | $(BIN)
	sh tools/polybuild -o $@ $(TEST_MLB)

test-poly: $(BIN)/test-poly
	$(BIN)/test-poly

all-tests: test test-poly

example: $(BIN)/demo
	./$(BIN)/demo

$(BIN)/demo: $(SRCS) examples/demo.sml examples/sources.mlb | $(BIN)
	$(MLTON) -output $@ examples/sources.mlb

$(BIN):
	mkdir -p $(BIN)

clean:
	rm -rf $(BIN)
