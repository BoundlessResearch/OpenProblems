# Complete Decidability of Infinitesimal-Timestep Independence for Linear-Guard Continuous-Time While Programs

## Question

Resolve the open problem **Complete Decidability of Infinitesimal-Timestep Independence for Linear-Guard Continuous-Time While Programs** in Formal Methods and Verification — Continuous-Time Temporal Logic. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch755D4D6.Domain4.SE2189_WhileDtTimestepIndependenceDecidable` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_SE2189` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Kei Imada, Kazuki Watanabe, Kohei Suenaga, Justin Hsu (2026-12-07), arXiv:2612.12153v1 [cs.LO], A Nonstandard Temporal Logic for Continuous-Time Verification (https://arxiv.org/abs/2612.12153) in Formal Methods and Verification — Continuous-Time Temporal Logic.

Background from the primary source abstract: Programming language researchers have developed a wide array of tools to reason about temporal properties of programs, but it remains unclear how to apply these discrete techniques to continuous-time systems. To bridge this gap, we propose a verification method for temporal properties of continuous-time systems by reduction to verification for standard, discrete-time programs. To demonstrate our approach, we first define a continuous-time trace semantics for an imperative language While$^{\mathrm{dt}}$ based on nonstandard analysis: our continuous-time semantics is obtained by smoothing the discrete-time semantics, where the timestep is taken

Verbatim excerpt from the primary source abstract: "To demonstrate our verification approach, we establish temporal properties of nine example continuous-time systems modeled in While$^{\mathrm{dt}}$, and develop a prototype implementation for automatically checking safety and liveness properties of While$^{\mathrm{dt}}$ programs."

## Sources

- [A Nonstandard Temporal Logic for Continuous-Time Verification (arXiv:2612.12153)](https://arxiv.org/abs/2612.12153)
