# Dependency-Guided Joint Witness Mutation and Backend-Specific Obligation Completeness for zkVM Underconstraint Detection

## Question

Let $\mathbb{F}_p$ be a prime field and let $\mathcal{M}_{\text{ISA}}$ be a deterministic ISA transition semantics (e.g., RV32IM) mapping an initial state and program $P$ to a unique valid execution trace $T^*(P)$. A zkVM arithmetization compiles $P$ into a multi-chip polynomial constraint system $\mathcal{C} = (\mathcal{T}_1, \dots, \mathcal{T}_m, \mathcal{E}_{\text{local}}, \mathcal{E}_{\text{bus}})$, where each chip $\mathcal{T}_i \in \mathbb{F}_p^{R_i \times C_i}$ is a witness matrix, $\mathcal{E}_{\text{local}}$ is a set of low-degree polynomial identities over rows of $\mathcal{T}_i$, and $\mathcal{E}_{\text{bus}}$ is a set of cross-chip multiset/lookup bus-balance constraints (e.g., LogUp / permutation arguments enforcing memory consistency, range checks, and recursion-chip delegation).

Given an honest witness $W = (T_1, \dots, T_m)$ satisfying $\mathcal{C}(W) = 0$, a **joint witness mutation** is a sparse perturbation $\Delta = (\Delta_1, \dots, \Delta_m)$ with total support $|\text{supp}(\Delta)| \le k$ spanning $r \ge 2$ coupled chips such that:
1. **Constraint Satisfaction**: $\mathcal{C}(W + \Delta) = 0$ (including exact cancellation of all cross-chip bus multiplicities in $\mathcal{E}_{\text{bus}}$);
2. **ISA Soundness Violation**: $\text{Decode}_{\text{ISA}}(W + \Delta) \neq T^*(P)$.

Let $G_{\text{dep}}(\mathcal{C})$ be the algebraic variable-constraint dependency hypergraph linking witness columns across local polynomials and cross-chip lookup/bus interactions.

**Open Problem (`SC2169`)**:
1. **Complexity and Tractability of Dependency-Guided Joint Mutation**: Given $(\mathcal{C}, W, G_{\text{dep}}(\mathcal{C}))$ and mutation radius $k \ge 2$, determine the exact parameterized complexity (in $k$, maximum polynomial degree $d$, and treewidth of $G_{\text{dep}}(\mathcal{C})$) of finding a valid soundness-violating joint perturbation $\Delta$ with $|\text{supp}(\Delta)| \le k$. Design a dependency-guided algebraic/SMT-assisted joint mutation algorithm that strictly beats $O(|W|^k)$ blind search by exploiting linear bus-cancellation invariants.
2. **Soundness-Complete Obligation Synthesis for Recursive zkVMs**: Formalize a minimal, backend-parametric obligation specification language $\mathcal{L}_{\text{ob}}$ capable of expressing both base-ISA constraints and recursive proof-verification chips (e.g., FRI/STARK verifier gadgets inside recursion VMs), and prove decidable coverage criteria determining when a finite obligation suite $\mathcal{O} \subset \mathcal{L}_{\text{ob}}$ is complete for a given class of bounded-degree polynomial underconstraints.
3. **Zero-False-Positive Witness Forgery Certificates**: Establish algebraic conditions on bus-balance polynomials under which candidate underconstraint witnesses found over a small field $\mathbb{F}_q$ or bounded trace length $R_0$ lift provably to valid forged proofs over full production prime fields $\mathbb{F}_p$ (e.g., BabyBear / Goldilocks / KoalaBear).

## Known

Zero-knowledge virtual machines (zkVMs) prove correct execution of standard ISA programs (such as RISC-V) by compiling execution traces into polynomial AIR/Plonkish/R1CS constraint systems over a finite field $\mathbb{F}_p$. Soundness requires every satisfying witness $W$ of the polynomial constraint system $\mathcal{C}(W) = 0$ to correspond to a valid ISA execution trace; an **underconstraint bug** occurs when a malicious prover can forge a witness $W' \neq W$ violating ISA semantics while still satisfying $\mathcal{C}(W') = 0$.

Wen, Ke, Liu, Chen, and Feng [arXiv:2611.29260] (NDSS 2027) introduce BEAK, an obligation-targeted semantic fuzzer that enumerates cross-zkVM security obligations across execution, memory, lookup, interaction, row, and timestamp layers. Across six production RISC-V zkVMs, BEAK detects 25 of 37 known bugs (67.6% vs. 13.5% for prior SOTA) and discovers 14 previously unknown bugs. However, the authors explicitly identify two fundamental gaps: (1) single-site witness mutations miss coupled multi-column/multi-chip underconstraints that require **dependency-guided joint mutation** across interacting tables, and (2) backend-specific architectures (such as SP1's recursion VM) introduce custom constraint structures outside the common obligation taxonomy -- motivating dependency-guided joint mutation and backend-specific predicates/templates whose formalization and evaluation are left to future work.

Primary source open-problem statement: "Evaluating these extensions is left to future work."

## Sources

- [Revealing Semantic Gaps in Zero-Knowledge Virtual Machines via Obligation-Targeted Semantic Fuzzing (arXiv:2611.29260)](https://arxiv.org/abs/2611.29260)
