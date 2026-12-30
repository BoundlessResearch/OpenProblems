# Parameterized Oracle Collapse W[1]^O1 = W[2]^O1 != W[3]^O1 and A[1]^O2 = A[2]^O2 != A[3]^O2

## Question

For $t \ge 1$ and a parameterized decision oracle $O$, let $\mathsf{A}[t]^O = \mathsf{A}[t](O)_{\mathrm{tail}}$ denote the class of parameterized problems decided by a parameter-bounded, tail-nondeterministic $t$-alternating oracle ARAM with balanced, tail-restricted access to $O$ (all nondeterministic guesses and oracle queries occur within the last $h(k)$ steps for a computable $h$, with query parameters bounded by a computable $g(k)$), and let $\mathsf{W}[t]^O = \mathsf{W}[t](O)_{\mathrm{tail}}$ denote the analogous oracle $\mathsf{W}[t]$-hierarchy classes where guessed integers are isolated in write-protected guess registers $g_0, g_1, \dots$ accessible only via indirect standard-register reads and the oracle instructions `SO_MOVE`, `GO_MOVE`, `ADDR_GO_MOVE`, `OO_MOVE`, and `QUERY` (with at most $O(1)$ guesses in every guess block after the first).

Conjecture of Bottesch (`arXiv:1712.05766v3`, Section 5): Do there exist computable parameterized oracles $O_1$ and $O_2$ such that downward separation fails at level 1–2 while holding above level 2, namely
$$\mathsf{W}[1]^{O_1} = \mathsf{W}[2]^{O_1} \neq \mathsf{W}[3]^{O_1} \quad\text{and}\quad \mathsf{A}[1]^{O_2} = \mathsf{A}[2]^{O_2} \neq \mathsf{A}[3]^{O_2}?$$

## Known

- **Unrelativized hierarchy collapse properties**: In the unrelativized setting (Flum and Grohe, 2006), downward separation is open in both the $\mathsf{W}$-hierarchy and $\mathsf{A}$-hierarchy (e.g., whether $\mathsf{W}[1] = \mathsf{W}[2]$ implies $\mathsf{W}[2] = \mathsf{W}[3]$), in contrast to $\mathsf{W[P]}$ where collapse at any level propagates upward to all of $\mathsf{W[P]H}$.
- **Relativized separations and collapses**: Bottesch (`arXiv:1712.05766v3`) introduced parameter-bounded, balanced, and tail-restricted parameterized oracle access for ARAMs and $\mathsf{W}[t]$-machines, showing (Theorem 7 and Corollary 9) an oracle $B$ separating classical $\mathsf{P}^B \neq \mathsf{NP}[h(n)\log n]^B$ while collapsing $\mathsf{FPT}(B) = \mathsf{W}[1](B) = \mathsf{W}[2](B) = \cdots = \mathsf{W[P]}(B)$ under unrestricted oracle access, and studying lowness of $\mathsf{FPT}$ for $\mathsf{W}[1]$ and non-upward-propagation in the $\mathsf{W}$- and $\mathsf{A}$-hierarchies.
- **Status through December 2026**: No oracle construction establishing $\mathsf{W}[1]^{O_1} = \mathsf{W}[2]^{O_1} \neq \mathsf{W}[3]^{O_1}$ or $\mathsf{A}[1]^{O_2} = \mathsf{A}[2]^{O_2} \neq \mathsf{A}[3]^{O_2}$ under computable parameterized oracles is known; the conjecture remains open.

In the primary source ([arXiv:1712.05766](https://arxiv.org/abs/1712.05766)), the authors state verbatim: "The central conjecture of parameterized complexity states that FPT is not equal to W[1], and is generally regarded as the parameterized counterpart to P != NP."

## Sources

- Ralph C. Bottesch, *On $\mathsf{W}[1]$-Hardness as Evidence for Intractability*, [`arXiv:1712.05766v3`](https://arxiv.org/abs/1712.05766) (July 2018; Section 2.1, Section 3, and Section 5).
