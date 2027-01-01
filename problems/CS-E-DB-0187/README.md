# Decidability, Complexity, and Branching-Database Completeness for Bag Containment of Gamma-, Beta-, and Berge-Acyclic Conjunctive Queries

## Question

1. **Decidability and Complexity Across Intermediate Acyclicity Classes**: For each class $\mathcal{C}_{L} \in \{\text{Berge-acyclic}, \gamma\text{-acyclic}, \beta\text{-acyclic}\}$ of constant-free Boolean CQs, determine whether $\mathsf{BagCQC}(\mathcal{C}_{L}, *)$ is decidable. In particular, establish whether $\mathsf{BagCQC}(\gamma\text{-acyclic}, *)$ or $\mathsf{BagCQC}(\text{Berge-acyclic}, *)$ remains in $\mathsf{NP}$ (or decidable in elementary time), or whether it is already polynomial-time (or Turing) equivalent to unrestricted $\mathsf{BagCQC}(*, *)$.
2. **Maximal Class for Branching-Database Separator Completeness**: Characterize the maximal syntactic class $\mathcal{C}_{L} \supseteq \mathcal{H}$ of constant-free Boolean CQs for which a polynomially parameterized family of tree-structured branching databases (generalizing Definition 3.3 and Lemma 3.4) is separator-complete for $\mathsf{BagCQC}(\mathcal{C}_{L}, *)$, so that $Q \sqsubseteq P$ reduces to infeasibility of a finite exponent-domination linear program as in Theorem 3.7.

## Known

Let $\mathsf{BagCQC}(\mathcal{C}_{L}, \mathcal{C}_{R})$ denote the containment problem for constant-free Boolean conjunctive queries (CQs) under bag-set semantics: given $Q_{1} \in \mathcal{C}_{L}$ and $Q_{2} \in \mathcal{C}_{R}$, decide whether $Q_{1} \sqsubseteq Q_{2}$, meaning $\hom(Q_{1}, \mathcal{D}) \le \hom(Q_{2}, \mathcal{D})$ for every finite set-valued database $\mathcal{D}$. Let $\mathcal{H}$ denote the class of hierarchical CQs (for every pair of variables $x, y$, their atom sets $\mathrm{at}(x), \mathrm{at}(y)$ are either disjoint or comparable by inclusion), $\mathcal{H}_{\mathsf{SJF}}$ the self-join-free hierarchical CQs, and $\mathcal{A}$ the $\alpha$-acyclic CQs.

In `arXiv:2612.23348v1`, Comer establishes two sharp boundary results:
- **Left-hand hierarchical tractability (Theorem 3.8)**: $\mathsf{BagCQC}(\mathcal{H}, *)$ is $\mathsf{NP}$-complete (tightening the 2-coNEXP upper bound of Konstantinidis et al. 2026 for join-uniform CQs). The proof introduces **branching databases** $B_{Q}(\mathbf{b})$ parameterized by a positive branching vector $\mathbf{b} \in \mathbb{N}_{>0}^{\mathrm{var}(Q)}$ (Definition 3.3). By Lemma 3.4, for any CQ $P$, the homomorphism count into $B_{Q}(\mathbf{b})$ has the exact polynomial form
  $$\hom(P, B_{Q}(\mathbf{b})) = \sum_{\varphi \in \mathrm{Hom}(P, Q)} \prod_{x \in \mathrm{var}(Q)} b_{x}^{c_{\varphi}(x)},$$
  where $c_{\varphi}(x) = \mathrm{cc}(G_{P}[\varphi^{-1}(\mathrm{desc}_{Q}(x))])$ counts connected components in the Gaifman graph $G_{P}$ induced by the preimage of the descendants of $x$ in the variable forest of $Q$. Theorem 3.7 proves that $B_{Q}(\mathbf{b})$ is separator-complete for $\mathsf{BagCQC}(\mathcal{H}, *)$: $Q \sqsubseteq P$ holds if and only if a corresponding linear program (LP (4)) is infeasible, and Helly's theorem reduces any witness to at most $|\mathrm{var}(Q)| + 1$ homomorphisms.
- **Right-hand hardness equivalence (Theorem 4.1, Theorem 5.6, Corollary 6.2)**: $\mathsf{BagCQC}(*, \mathcal{A})$, $\mathsf{BagCQC}(*, \mathcal{H})$, and even $\mathsf{BagCQC}(\mathcal{A}, \mathcal{H}_{\mathsf{SJF}})$ are all polynomial-time many-one equivalent to the Information Inequality Problem (IIP) and Max-IIP (as well as their unary variants via shared-key encryption penalties $\Delta(K, \mathcal{L})$).

By contrast, on the left-hand side, $\mathsf{BagCQC}(\mathcal{A}, *)$ is already equivalent to unrestricted $\mathsf{BagCQC}(*, *)$ (since adding one fresh full atom makes $Q_{1}$ $\alpha$-acyclic without changing bag containment), whereas $\mathsf{BagCQC}(\mathcal{H}, *)$ is $\mathsf{NP}$-complete. Strictly between $\mathcal{H}$ and $\mathcal{A}$ in Fagin's hypergraph acyclicity hierarchy lie **Berge-acyclic** (incomparable with $\mathcal{H}$), **$\gamma$-acyclic**, and **$\beta$-acyclic** CQs, for all three of which decidability of $\mathsf{BagCQC}(\mathcal{C}_{L}, *)$ remains completely open (Section 1).

## Sources

- [Bag Containment with Hierarchical Queries (arXiv:2612.23348)](https://arxiv.org/abs/2612.23348)
