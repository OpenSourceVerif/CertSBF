.open:

.PHONY: open sbpf-init sbpf-update generator micro-test macro-test memory-test semantics-test code clean
.PHONY: legacy-micro-test legacy-macro-test FORCE

SEM = tests/semantics
BUILD = $(SEM)/target
REFERENCE = $(BUILD)/debug/certsbf-semantics
num ?= 0
seed ?= 0
remote ?= upstream

DEFAULT_FILE = $(CURDIR)/theory/Interpreter.thy

open:
	isabelle jedit -d . $(DEFAULT_FILE)

sbpf-init:
	@test -e tests/sbpf/.git || git submodule update --init -- tests/sbpf
	@git -C tests/sbpf remote get-url upstream >/dev/null 2>&1 || \
		git -C tests/sbpf remote add upstream https://github.com/anza-xyz/sbpf.git

sbpf-update: sbpf-init
	@test -z "$$(git -C tests/sbpf status --porcelain)" || \
		{ echo "Keep local sbpf changes before switching revisions"; exit 1; }
	git -C tests/sbpf fetch $(remote) main
	git -C tests/sbpf switch --detach FETCH_HEAD

$(REFERENCE): FORCE | sbpf-init
	@git -C tests/sbpf describe --always --dirty
	cargo build --manifest-path $(SEM)/Cargo.toml --target-dir $(BUILD)

$(BUILD)/model.ocaml: ROOT $(SEM)/Validation.thy $(wildcard theory/rBPF*.thy) \
	$(addprefix theory/,Interpreter.thy verifier.thy Assembler.thy Disassembler.thy ebpf.thy \
	vm.thy vm_state.thy rustCommType.thy Mem.thy Val.thy \
	MemoryRegion.thy MemoryMapping.thy MemoryAccess.thy MemoryProof.thy)
	isabelle build -e -d . CertSBF_Validation

$(BUILD)/check: $(BUILD)/model.ocaml $(SEM)/check.ml
	cp $< $(BUILD)/model.ml
	cp $(SEM)/check.ml $(BUILD)/
	cd $(BUILD) && ocamlfind ocamlopt -w -8 -package zarith,yojson -linkpkg -o check model.ml check.ml

ifneq ($(filter command line,$(origin num) $(origin seed)),)
$(BUILD)/micro.jsonl: FORCE
endif

generator $(BUILD)/micro.jsonl: $(REFERENCE)
	$(REFERENCE) micro $(num) $(seed) > $(BUILD)/micro.tmp
	mv $(BUILD)/micro.tmp $(BUILD)/micro.jsonl

micro-test: $(BUILD)/micro.jsonl $(BUILD)/check
	$(BUILD)/check < $<

macro-test: $(REFERENCE) $(BUILD)/check
	$(REFERENCE) macro > $(BUILD)/macro.jsonl
	$(BUILD)/check < $(BUILD)/macro.jsonl

memory-test: $(REFERENCE) $(BUILD)/check
	$(REFERENCE) memory $(num) $(seed) > $(BUILD)/memory.jsonl
	$(BUILD)/check < $(BUILD)/memory.jsonl

semantics-test: micro-test macro-test memory-test

legacy-micro-test:
	@cd ./tests/exec_semantics && \
	eval $$(opam env) && \
	ocamlc -c step_test.ml && \
	ocamlfind ocamlc -o step -package yojson -linkpkg step_test.cmo step.ml && \
	./step

legacy-macro-test:
	@cd ./tests/exec_semantics && \
	ocamlc -c interp_test.ml && \
	ocamlc -o test interp_test.cmo test.ml && \
	./test

code:
	@echo "Analyzing code statistics"
	@echo "Solana VM (excluded JIT)"
	cd tests/rbpf/src && cloc assembler.rs disassembler.rs ebpf.rs verifier.rs lib.rs program.rs vm.rs
	@echo "Solana JIT Compiler"
	cd tests/rbpf/src && cloc jit.rs x86.rs
	@echo "SBPF Syntax"
	cd theory && cloc --force-lang="OCaml" Mem.thy Val.thy ebpf.thy rBPFCommType.thy rBPFSyntax.thy vm_state.thy
	@echo "SBPF Semantics"
	cd theory && cloc --force-lang="OCaml" Interpreter.thy rBPFDecoder.thy
	@echo "SBPF Verifier"
	cd theory && cloc --force-lang="OCaml" vm.thy verifier.thy VerifierSafety.thy
	@echo "SBPF Assembler-Disassembler"
	cd theory && cloc --force-lang="OCaml" Assembler.thy ConsistencyCommProof.thy ConsistencyProof.thy ConsistencyProof1.thy ConsistencyProof2.thy Disassembler.thy
	@echo "SBPF JIT"
	cd theory && cloc --force-lang="OCaml" JIT.thy JITCommType.thy rustCommType.thy x86.thy x86CommType.thy
	@echo "SBPF JIT Proof"
	cd theory && cloc --force-lang="OCaml" bpfConsistencyAux.thy bpfConsistencyAux1.thy bpfConsistencyAux2.thy bpfConsistencyAux3.thy
	@echo "SBPF x64 Model"
	cd theory && cloc --force-lang="OCaml" x64Assembler.thy x64Syntax.thy x64Semantics.thy x64Disassembler.thy
	@echo "SBPF x64 Proof"
	cd theory && cloc --force-lang="OCaml" BitsOpMore.thy BitsOpMore2.thy BitsOpMore3.thy BitsOpMore4.thy x64C*.thy x64De*.thy  x64E*.thy  x64_*.thy
	@echo "SBPF Validation  Framework"
	cd tests && cloc exec_semantics/glue.ml rbpf/step_test_random/src/*.rs rbpf/step_test_fixed/src/*.rs
	@echo "SBPF Executable Semantics"
	cd tests/exec_semantics && cloc --force-lang="OCaml" interp_test.ml

clean:
	rm -rf $(BUILD)
	rm -f tests/exec_semantics/step tests/exec_semantics/test tests/exec_semantics/*.cmi tests/exec_semantics/*.cmo
