# Binary-Level Cap-Soundness Verification for Affine-Typed Multi-Agent LLM Budget Enforcement

## Question

Consider a multi-agent LLM orchestration runtime enforcing a hard monetary or token spending cap $C > 0$ across concurrent delegated sub-agents via an affine ownership type system (such as the memory-safe Rust crate `token-budgets`, Khan, arXiv:2606.04056v1) that forbids aliasing, double-spending, and use-after-delegation of cost-bearing budget tokens at source level. While source-level affine typing eliminates delegation-fanout races at compile time and achieves zero cap overshoot in live-API tests, Khan explicitly notes that binary-level cap-soundness on the compiled executable remains open. Establish an end-to-end verified compilation and runtime-enforcement theorem proving that for any compiled machine-code binary $B = \mathrm{Compile}(P)$ generated from a well-typed affine-budget program $P$ interacting with asynchronous network I/O and retry loops: (1) every reachable machine-level execution trace $\tau$ of $B$ preserves non-bypassable budget conservation $\sum_{e \in \tau} \mathrm{cost}(e) \le C$ under compiler optimizations, stack unwinding, and concurrent thread interleavings; and (2) quantify the minimum static over-reservation factor required to maintain binary-level cap-soundness under bounded per-call estimator error $\eta$.

## Known

Autonomous LLM-agent retry and fanout loops have caused severe production cost overruns across orchestration frameworks, motivating type-theoretic resource accounting. Khan (arXiv:2606.04056v1, Jun 2026) catalogs 63 confirmed production incidents across 21 frameworks and demonstrates source-level affine budget enforcement in Rust, leaving binary-level cap-soundness on the running binary open.

As stated in the primary source: "Binary-level cap-soundness on the running binary is left open."

## Sources

- [Token Budgets: An Empirical Catalog of 63 LLM-Agent Budget-Overrun Incidents, with an Affine-Typed Rust Mitigation as a Case Study (arXiv:2606.04056)](https://arxiv.org/abs/2606.04056)
