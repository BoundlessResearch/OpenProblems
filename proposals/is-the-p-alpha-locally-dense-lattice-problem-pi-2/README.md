# Is the $(p,\alpha)$-Locally Dense Lattice Problem $\Pi_2^p$-complete for $1\le p<\log_2 3$?

## Question

For $p\ge1$ and $\alpha>0$, $(p,\alpha)$-LDLP takes $A\in\mathbb Z^{m\times n}$ of rank $n$, $s\in\mathbb Z^m$, a positive integer $\ell$ and $T\in\mathbb Z^{k\times m}$ (integers in binary) and asks whether (1) $\lambda_1^{(p)}(\mathcal L(A))\ge\ell$ and (2) $\{0,1\}^k\subseteq\{Tv : v\in(s+\mathcal L(A)),\ \lVert v\rVert_p\le\alpha\ell\}$. It lies in $\Pi_2^p$. Is $(p,\alpha)$-LDLP $\Pi_2^p$-complete under deterministic polynomial-time many-one reductions for every (constant) $1\le p<\log_2 3$ and every $\alpha\in(2^{-1/p},1)$?

## Known

Hirahara and Ogitsuka, "On the Complexity of Locally Dense Lattices" (MFCS 2026, LIPIcs.MFCS.2026.66; arXiv:2608.14975v1, "2026-08-15"). Proposition 2.5: $(p,\alpha)$-LDLP is in $\Pi_2^p$ for every $p\in[1,\infty]$ and $\alpha>0$. Theorem 1.1: it is $\Pi_2^p$-complete for every constant $p\in[\log_2 3,\infty)$ and $\alpha\in(2^{-1/p},1)$, and for $p=\infty$ and $\alpha\in(1/2,1)$. Section 1.4, quoted verbatim: "It remains open whether the same holds for every 1 ≤ p < log2 3 and every α ∈ (2^{-1/p}, 1). The obstacle in our proof is the step that forces sufficiently short vectors in Wan's shifted coset to be Boolean." The hardness proofs build on Wan's deterministic construction of locally dense lattices (arXiv:2603.27398). The paper also shows that the coefficient and coset formulations of local density give mutually reducible promise problems. arXiv queries (abs:"locally dense lattice"; ti:lattice with abs:"polynomial hierarchy") and a web search in December 2026 found no result for $p<\log_2 3$.

## Sources

- [On the Complexity of Locally Dense Lattices](https://arxiv.org/abs/2608.14975)
- [On the Complexity of Locally Dense Lattices (MFCS 2026)](https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.MFCS.2026.66)
- [NP-hardness of SVP in Euclidean Space](https://arxiv.org/abs/2603.27398)
