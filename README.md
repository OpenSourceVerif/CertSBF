# A complete formal semantics of eBPF instruction set architecture for Solana

Note that we only test our project on
- Windows 11 + WSL2 (Ubuntu 22.04 LTS)
- Ubuntu 22.04 LTS

plus `CPU: Intel(R) Core(TM) Ultra 7 155H   1.40 GHz` + `RAM 32G` + `Core: 16`

_We record how we install all necessary packages on a fresh Ubuntu22.04 environment._ see `intall_log.md`
# 1. SBPF ISA Semantics
The Isabelle ISA model supports sBPF V0 through V4. The reference interpreter is pinned by the [tests/sbpf](tests/sbpf) submodule. Use `assemble_sbpf` and `disassemble_sbpf` with the same version as the interpreter. The original `assemble` and `disassemble` functions retain the encoding used in the paper.

## 1.1 Install Isabelle/HOL and AFP
- [Isabelle/HOL 2024](https://isabelle.in.tum.de/) (please set your PATH with e.g. `/YOUR-PATH/Isabelle2024`)

- [Isabelle AFP](https://www.isa-afp.org/download/) (unzip the AFP to your PATH, e.g. `/YOUR-PATH/afp`)

```shell
# set PATH 
vim  ~/.bashrc # export PATH=$PATH:/YOUR-PATH/Isabelle2024/bin:...
source ~/.bashrc

# test isabelle/hol
isabelle version # Isabelle2024

# config AFP
cd /YOUR-PATH/afp/thys
isabelle components -u . # Add AFP to ...

# go to our repo folder and open this project in jedit
cd /OUR-REPO

# adding the following libs when install on WSL2 with Ubuntu 22.04.3 LTS (GNU/Linux 5.15.153.1-microsoft-standard-WSL2 x86_64)
sudo apt-get install libxi6 libxtst6 libxrender1 fontconfig
```

## 1.2 Check the SBPF ISA semantics
This command starts up the IDE of Isabelle/HOL (JEdit), opens the `Interpreter.thy` file, and checks the semantics automatically.
```shell
make
```
If you want to check another file, just click it on JEdit and the Isabelle/HOL checker then validates it automatically.

## 1.3 Link to paper

| Paper      | Code      |
| ------------- | ------------- |
| Syntax (Section 4.1, Fig 4) | `theory/rBPFSyntax.thy#L41` |
| Semantics (Section 4.2) | `theory/Interpreter.thy#L510`, `theory/Interpreter.thy#L608` |

# 2. Validation Framework

## 2.1 Install Rust, OCaml and related packages

First, check the Official [Rust web](https://www.rust-lang.org/tools/install) to install Rust.
The following instructions explains how to install OCaml + packages
```shell
# install opam

sudo apt install opam
# In the case you fail to install opam
# Note1: you may need the two commands before install opam, i.e. `add-apt-repository ppa:avsm/ppa` and `apt update`
# Note2: you may need to change your source list to focal source if `add-apt-repository ppa:avsm/ppa` fails


# install ocaml+coq by opam
opam init
# install ocaml
opam switch create sbpf ocaml-base-compiler.4.14.1

eval $(opam env)

opam switch list
#   switch  compiler      description
->  sbpf     ocaml.4.14.1  sbpf

# Note3: Once you get a warning here, please do `eval $(opam env)`, restart your computer/VM, and do `eval $(opam env)` again

# make sure your ocaml is 4.14.1 and from `/home/bob/.opam/sbpf/bin/ocaml`
which ocaml

# install necessary packages
opam install ocamlfind yojson zarith
```

## 2.2 Validate semantics
Run from the repository root with Isabelle, AFP Word_Lib, Rust and the OCaml environment above on PATH.

```sh
make semantics-test                    # pinned Rust revision, all three suites
make sbpf-update                       # fetch anza-xyz/sbpf main locally
make semantics-test                    # compare against that checkout
make micro-test num=1000 seed=42       # add 1000 reproducible random cases
make macro-test                        # program-level cases only
make memory-test num=100 seed=42      # fixed cases plus 100 random cases per version
```

The first run initializes the [fork](https://github.com/shenghaoyuan/sbpf) as `origin` and exports the current Isabelle model to `tests/semantics/target/model.ml`. The Rust driver uses the submodule working tree, including local edits. Use `make sbpf-update remote=origin` to select the fork's main branch. On a clean submodule, `git submodule update --init -- tests/sbpf` restores the pinned revision.

- `make micro-test` checks all 256 opcode bytes for each version against Rust's `RequisiteVerifier`. For accepted programs it checks decoding, assembly round trips, registers R0–R10 and PC at every step, and the final interpreter result. Stores are followed by a load.
- `make macro-test` uses the Rust assembler, upstream packet fixtures, a loop and a registered syscall.
- `make memory-test` checks the four access widths, read-only data, stack, heap, input slices, aliasing, invalid layouts, access violations, handler retries, copy-on-write and a memory-writing syscall.
- Each suite checks both single steps and whole-program execution against Rust's interpreter. The comparison includes terminal error details, CU consumption, handler calls, input bytes and the observed regions. Memory cases also compare the affected heap, stack and redirected buffers. JIT execution is outside these suites.
- `make generator num=1000 seed=42` saves a batch in `tests/semantics/target/micro.jsonl` for replay with `make micro-test`. A rebuilt Rust driver regenerates the batch.
- `make legacy-micro-test` and `make legacy-macro-test` retain the paper's OCaml snapshots and solana_rbpf 0.8.2 fixtures.

## 2.3 Link to paper

| Paper      | Code      |
| ------------- | ------------- |
| Validation Framework (Section 5) | isabell/hol: glue code1 `theory/Interpreter.thy#L651` + glue code2 `theory/Interpreter.thy#L683` + extraction declration `theory/bpf_generator.thy#L15`, OCaml: glue code `tests/exec_semantics/glue.ml`, interpreter_test `tests/exec_semantics/interp_test.ml`, step_test `tests/exec_semantics/step_test.ml` |

# 3. Solana VM applications

## 3.1 Solana Assembler and Disassembler (Section 6.1)

| Paper      | Code      |
| ------------- | ------------- |
| Solana Assembler | `theory/Assembler.thy#L227` |
| Solana Disassembler | `theory/Disassembler.thy#L515` |
| Consistency Proof (Theorem 6.3) | `theory/ConsistencyProof.thy#L8` |


## 3.2 Solana Verifier (Section 6.2)

| Paper      | Code      |
| ------------- | ------------- |
| Solana Verifier | `theory/verifier.thy#L235` |
| Solana Verifier Proof (Lemma 6.4) | `theory/VerifierSafety.thy#L13` |

## 3.3 Solana x64 JIT Compiler (Section 6.3)

| Paper      | Code      |
| ------------- | ------------- |
| x64 model | `theory/x64Semantics.thy` |
| x64 equivalence proof | `theory/x64DecodeProof.thy#L11`: has sufficiently provided the infrastructure for proving the Solana JIT correctness |
| Solana JIT | `theory/JITCommType.thy#L264` |
| Solana JIT Proof | `theory/bpfConsistencyAux.thy`, `theory/bpfConsistencyAux1.thy`, `theory/bpfConsistencyAux2.thy`, `theory/bpfConsistencyAux3.thy` |


# 4. Code Statistics (Section 7.1)
## 4.1 Install the `cloc` tool
```shell
sudo apt-get install cloc
``` 
## 4.2. Run the following command to get the lines of code 
Note that currently `cloc` doesn't support Isabelle/HOL now, we specify the lanuage to OCaml because both use `(* *)` as comments.
```shell
make code
```
