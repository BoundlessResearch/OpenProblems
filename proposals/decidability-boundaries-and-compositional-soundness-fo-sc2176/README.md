# Decidability Boundaries and Compositional Soundness for Specification-Centered Formal Verification of Under-Constrained Arithmetic ZKP Circuits

## Question

Let $p$ be a large prime (e.g., $p \approx 2^{254}$) and let $C(x, w, y)$ be a modular arithmetic constraint system over $\mathbb{F}_p$ composed of $r$ interconnected sub-circuits $C_1, \dots, C_r$, where each $C_j$ is a finite set of degree-$\le d$ polynomial equations $P_{j, \ell}(x_j, w_j, y_j) = 0$ over $\mathbb{F}_p$ with public inputs $x \in \mathbb{F}_p^{n_{\text{in}}}$, private witnesses $w \in \mathbb{F}_p^{n_w}$, and outputs $y \in \mathbb{F}_p^{n_{\text{out}}}$.

Given a high-level functional specification $F: \mathcal{X} \to \mathbb{F}_p^{n_{\text{out}}}$ (defined over a subset $\mathcal{X} \subseteq \mathbb{F}_p^{n_{\text{in}}}$ via bit-vector / integer-arithmetic predicates and range constraints), the circuit $C$ is:
- **Globally Sound** with respect to $F$ if
$$\forall x \in \mathcal{X},\; \forall w \in \mathbb{F}_p^{n_w},\; \forall y \in \mathbb{F}_p^{n_{\text{out}}},\quad C(x, w, y) = 0 \implies y = F(x).$$
- **Weakly Deterministic** if for every $x \in \mathcal{X}$, there is at most one output $y$ for which $\exists w,\, C(x, w, y) = 0$.

Checking global soundness directly via finite-field Groebner bases or monolithic SMT solving is doubly exponential in $n_w$ in the worst case, while local per-gate or per-template checks are incomplete whenever cross-module range invariants (e.g., limb overflow bounds for non-native big-integer arithmetic) are needed to rule out wrap-around modulo $p$.

**Open Problem (SC2176):**
1. **Parameterized Decidability and Complexity of Compositional Verification**: Identify natural syntactic/algebraic classes of modular R1CS/Plonkish circuits (parameterized by treewidth $t$ of the variable-constraint incidence graph, maximum polynomial degree $d$, and bit-width of range-checked limbs) for which global soundness against integer/bit-vector specifications $F$ is decidable in fixed-parameter tractable (FPT) or coNP time, versus proving sharp $\Pi_2^p$-hardness or EXPSPACE lower bounds when cross-module modular wrap-around interacts with non-linear constraints.
2. **Complete Modular Invariant Inference**: Characterize necessary and sufficient conditions under which local module-level specification contracts $\{(\text{Pre}_j, \text{Post}_j)\}_{j=1}^{r}$ (using only linear range invariants $0 \le v < 2^k < p$ and polynomial identities of bounded degree) are *relatively complete* for proving global soundness of composed ZKP circuits without monolithic whole-circuit ideal-membership solving.

## Known

Zero-Knowledge Proof (ZKP) systems such as Groth16, PLONK, and Halo2 encode computations as arithmetic constraint systems (R1CS or Plonkish gates) over large prime fields $\mathbb{F}_p$. The most severe real-world ZKP vulnerabilities arise from *under-constrained circuits*, where a malicious prover can supply a bogus witness satisfying all polynomial constraints while violating the intended semantic specification. In their Systematization of Knowledge (SoK), Kolozyan et al. (2026) audit the landscape of ZKP security analyzers and formal verification (FV) tools, demonstrating that existing static analyzers detect only local syntactic/constraint-graph bugs while missing global semantic, cross-template, and cryptographic-primitive integration errors. They explicitly identify specification-centered formal verification tools beyond local constraint checks as the central open frontier.

The exact verbatim quote appears in Kolozyan et al. (arXiv:2607.23752, v2 2026-12-01) and is dual-verified in both `pdftotext -raw` and `pypdf` extractions. The SoK documents that automated specification-centered formal verification beyond local constraint checks remains a major unresolved research gap.

Primary source open-problem statement: "The largest gaps thus lie beyond local constraint checks, pointing to specification-centered and FV tools as a promising direction for future work."

## Sources

- [SoK: ZKP Security Tools and Verification (arXiv:2607.23752)](https://arxiv.org/abs/2607.23752)
