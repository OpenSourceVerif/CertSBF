# Validation Framework

## Folder Structure

- **`./sbpf`** contains the pinned Rust interpreter submodule.
- **`./semantics`** compares the Rust interpreter and the current Isabelle export. See [validation commands](../README.md#22-validate-semantics).
- **`./rbpf`** retains the legacy Solana eBPF VM and the paper’s program and instruction tests.
- **`./data`**: Stores all benchmarks and test data.
- **`./exec_semantics`** holds the legacy OCaml snapshots and glue code.