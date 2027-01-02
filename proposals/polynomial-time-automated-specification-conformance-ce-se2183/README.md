# Polynomial-Time Automated Specification-Conformance Certification of Optimizing WebAssembly-to-Native Compilation Passes

## Question

Resolve the open problem **Polynomial-Time Automated Specification-Conformance Certification of Optimizing WebAssembly-to-Native Compilation Passes** in Compilers and Formal Verification — Verified WebAssembly Compilation. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch752D4D6.Domain4.SE2183_PolyTimeWasmCompilerSpecConformance` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2183` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Shun Kashiwa, Sierra Rowley, Daniel Bonkowsky, Vivien Rindisbacher, Shravan Narayan, Deian Stefan (2026-12-26), arXiv:2612.42643v1 [cs.PL], A fast, formally verified, and trustworthy Wasm compiler (https://arxiv.org/abs/2612.42643) in Compilers and Formal Verification — Verified WebAssembly Compilation.

Background from the primary source abstract: We describe Unute, the first formally verified WebAssembly (Wasm) compiler. Wasm is widely used as an intermediate language for isolation: systems ranging from Firefox to Akamai's serverless platform simply compile untrusted code to Wasm (before compiling to native code) to get isolation "for free". Alas, the recent flurry of AI-driven vulnerability reports has not spared the Wasm ecosystem: toolchains like Wasmtime release security patches almost weekly. Rather than chasing bugs, we address correctness at the source: we implement Unute in Rocq and, like recent verification efforts, use AI agents to develop its proof. Unlike these efforts, ho

Verbatim excerpt from the primary source abstract: "Unute implements Wasm 1.0 to spec and is fast: on SPEC 2006, it matches production wasm2c (compiled with Clang) and is more than twice as fast as vWasm, even with CompCert as its backend, while providing much stronger guarantees."

## Sources

- [A fast, formally verified, and trustworthy Wasm compiler (arXiv:2612.42643)](https://arxiv.org/abs/2612.42643)
