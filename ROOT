session Solana_rBPF in theory = HOL +
  sessions Word_Lib "HOL-Library"
  theories
    Interpreter
    MemoryProof
    verifier
    Disassembler

session CertSBF_Validation in "tests/semantics" = Solana_rBPF +
  sessions "HOL-Library"
  theories Validation
  export_files (in "target") [2] "**:code/**"
