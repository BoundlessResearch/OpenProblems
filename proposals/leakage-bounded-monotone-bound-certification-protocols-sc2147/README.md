# Leakage-Bounded Monotone Bound-Certification Protocols for Zero-Knowledge Tracking of Open Optimization Problems Without Disclosing Witnesses

## Question

Let $\mathcal{I}$ be an NP-verifiable optimization instance with feasible witness domain $\mathcal{F} \subseteq \{0, 1\}^n$, polynomial-time objective $f : \mathcal{F} \to \mathbb{Q}$, and unknown global optimum $f^* = \min_{w \in \mathcal{F}} f(w)$. Consider a $T$-round public leaderboard protocol $\Pi$ among mutually distrustful provers $P_1, \dots, P_m$ and a public verifier $V$ with security parameter $\lambda$. In round $t \in \{1, \dots, T\}$, a prover holding a private witness $w_t \in \mathcal{F}$ publishes a succinct non-interactive zero-knowledge argument $\pi_t$ and a public bound claim $s_t \in \mathbb{Q}$ (or a commitment $c_t = \mathrm{Com}(s_t)$) certifying:
1. **Validity and Strict Monotone Improvement:** $w_t \in \mathcal{F}$ and $f(w_t) \le s_t < s_{t-1}$ (without requiring knowledge of $f^*$ or revealing $w_t$);
2. **Non-Malleable Priority Attribution:** No PPT adversary observing transcripts $\{(\pi_j, s_j)\}_{j < t}$ can forge an equal-or-better proof $\pi'$ for $s' \le s_t$ without independently possessing a valid witness $w'$ (simulation-extractability); and
3. **Bounded Witness-Entropy Leakage:** Over $T$ improving rounds, the conditional min-entropy loss of the hidden witnesses $w_1, \dots, w_T$ given the public transcript $\mathrm{View}_V(\Pi)$ is strictly bounded by a target budget $L(T, \{s_t\})$ beyond the unavoidable information revealed by the scalar sequence $(s_1, \dots, s_T)$ itself.

**Open Questions:**
1. **Transparent Recursive Monotone Bound Certification:** Construct a transparent (no trusted Phase-2 setup) non-interactive proof system for $T$-round monotone bound tracking on algebraic/combinatorial optimization problems that simultaneously achieves $O(\mathrm{poly}(\lambda))$ per-round proof size, $O(\mathrm{poly}(\lambda))$ public audit time independent of $T$, and simulation-extractable priority binding (preventing proof-grinding or witness-stealing across rounds), or prove a lower bound on the per-round prover overhead required for simulation-extractable transparent aggregation.
2. **Exact Information-Theoretic Leakage of Quantized vs. Exact Bound Sequences:** For a solver publishing $T$ strictly improving bounds $s_1 > \dots > s_T$ on an unknown-optimum problem, characterize the optimal public bound-quantization (or randomized threshold-bucketing) schedule that maximizes public progress resolution while bounding the adversary's speedup in offline witness search over $\mathcal{F}(s_T)$ relative to an unguided solver.

## Known

Evaluating frontier solvers and LLMs on open mathematical and combinatorial optimization problems creates a tension between verifiable priority/progress tracking and witness secrecy: publishing a newly discovered construction immediately exposes the witness (enabling benchmark contamination or uncredited reuse), whereas withholding proofs prevents public verification. In *P4Bench* (arXiv:2612.47714), Zhao et al. build 86 Circom/Groth16 verifier circuits (51 solvable, 35 open-frontier) allowing solvers to publish 723-byte zero-knowledge proofs certifying that a hidden witness $w$ satisfies an algebraic or combinatorial relation or achieves a fixed graded threshold $f(w) \le s_i$.

In Section 6 (Conclusion) and Limitations, the authors note two coupled challenges: first, for open optimization problems where the true optimum $f^* = \inf_{w \in \mathcal{F}} f(w)$ is unknown, a long-running public leaderboard needs to certify a *strictly improving monotone sequence* of bounds $s_1 > s_2 > \dots > s_T$ across multiple competing solvers; second, publishing tight certified bounds $s_t$ progressively narrows the feasible set $\mathcal{F}(s_t) = \{w \in \mathcal{F} : f(w) \le s_t\}$ and may leak structural information about $w$ or enable adaptive offline search against the public circuit. As the authors explicitly state:
> "Future work could track progress on open optimization problems by certifying successively tighter bounds even when the optimum is unknown."

- **Primary Source Confirmation**: arXiv:2612.47714 (2026-12-30) uses single-party Phase-2 Groth16 circuits with fixed static scoring thresholds per task and explicitly leaves certifying successively tighter bounds on open optimization problems with unknown optima to future work.
- **Openness Check (through 2026-12-31)**: Standard IVC/PCD (Halo, Nova) and simulation-extractable SNARKs address generic computation proofs, but do not characterize the optimal resolution-vs-witness-leakage trade-off or transparent multi-prover priority-bound aggregation for open optimization leaderboards.

## Sources

- [P$^{4}$Bench: Proof-Carrying, Publicly Verifiable, and Privacy-Preserving LLM Evaluation via Zero-Knowledge Proofs (arXiv:2612.47714)](https://arxiv.org/abs/2612.47714)
