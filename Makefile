SHELL := /bin/bash
.SHELLFLAGS := -eo pipefail -c
CXX ?= g++
CXXFLAGS ?= -O3 -march=native
COMMON := -std=c++20 -Wall -Wextra -fopenmp
export LC_ALL := C
export OMP_NUM_THREADS ?= 4
M := 262144
SMALL := 96
PROGRAMS := base_sweep records check_records binary_sweep binary_links word_sweep single_step
.PHONY: all lean test smoke check artifacts reproduce bases bounds records binary bridge tail crosscheck direct words single
all: $(addprefix build/,$(PROGRAMS))

build:
	mkdir -p $@

build/%: src/%.cpp | build
	$(CXX) $(CXXFLAGS) $(COMMON) $< -o $@

lean: | build
	cd lean && export LEAN_PATH=../build && for f in Translation Prime Filters Characterization Intervals; do \
	  lean -o "../build/$$f.olean" "$$f.lean"; done > ../build/lean.txt
	diff -u results/lean.txt build/lean.txt

test: smoke
	python3 tests/theorems.py

smoke: all
	build/binary_sweep test
	build/binary_links test
	build/word_sweep test
	build/single_step test
	build/base_sweep direct $(SMALL) 2 $(SMALL) | sort -n >build/direct-small.txt
	build/base_sweep mirror $(SMALL) 2 $(SMALL) | sort -n | cmp - build/direct-small.txt
	cut -d " " -f1-3 build/direct-small.txt | build/records $(SMALL) >build/small-curve.txt 2>build/small-refinements.txt
	cut -d " " -f1-3 build/direct-small.txt | build/check_records $(SMALL) build/small-curve.txt >build/small-checks.txt
	python3 tests/small.py $(SMALL)

artifacts:
	sha256sum -c results/SHA256SUMS
	python3 tests/artifacts.py

check: lean test artifacts

# The following computations are expensive. Each command checks its own output.
bases: build/base_sweep
	build/base_sweep mirror $(M) 2 $(M) | cut -d " " -f1-3 | sort -n >build/mirror.txt
	gzip -dc results/base-bounds.txt.gz | cmp - build/mirror.txt

direct: build/base_sweep
	build/base_sweep direct $(M) 2 $(M) | cut -d " " -f1-3 | sort -n >build/direct.txt
	gzip -dc results/base-bounds.txt.gz | cmp - build/direct.txt

bounds: build/check_records
	gzip -dc results/base-bounds.txt.gz | build/check_records $(M) results/records.txt >build/checks.txt
	cmp results/record-checks.txt build/checks.txt

records: build/records
	gzip -dc results/base-bounds.txt.gz | build/records $(M) >build/records.txt 2>build/refinements.txt
	cmp results/records.txt build/records.txt

binary: build/binary_sweep
	build/binary_sweep full | tee build/sweep.txt
	cmp results/binary-sweep.txt build/sweep.txt

bridge: build/binary_links
	build/binary_links bridge | tee build/bridge.txt
	cmp results/binary-bridge.txt build/bridge.txt

tail: build/binary_links
	build/binary_links tail | tee build/tail.txt

reproduce: check bases records bounds binary bridge tail

words: build/word_sweep
	build/word_sweep full | tee build/words.txt
	cmp results/binary-sweep.txt build/words.txt

single: build/single_step
	build/single_step bridge
	build/single_step tail

crosscheck: check direct bounds words single
