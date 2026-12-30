# Can every MaxSim late-interaction similarity be closely approximated by a sparse infinite-dimensional inner product?

## Question

For query and document vector sets $U,V\subset\mathbb{R}^d$ the standard MaxSim late-interaction similarity is $S(U,V)=\sum_{u\in U}\max_{v\in V}\langle u,v\rangle$. A sparse infinite-dimensional vector is a finitely supported element of $\mathbb{R}^{\mathbb{N}}$ (finitely many nonzero coordinates). The question asks whether, for every embedding dimension $d\ge1$, token count $m\ge1$ and additive tolerance $\varepsilon>0$, there exist a uniform sparsity bound $s$ and feature maps $\varphi_Q,\varphi_D$ sending unit-ball $m$-token sets in $\mathbb{R}^d$ to finitely supported vectors in $\mathbb{R}^{\mathbb{N}}$, each with at most $s$ nonzero coordinates, such that $\lvert\langle\varphi_Q(U),\varphi_D(V)\rangle-S(U,V)\rvert\le\varepsilon$ for all such $U,V$. Does such a sparse approximation of all MaxSim similarities exist?

## Known

Killingback, Ingale, Zamani and Musco, "Quantifying and Expanding the Theoretical Capacity of Late-Interaction Retrieval Models" (arXiv:2607.05803, 7 Jul 2026), prove that MaxSim can exactly replicate the inner product between sparse infinite-dimensional vectors, and that no fixed finite-dimensional standard inner product can do so, separating late-interaction retrieval from single-vector models. They then write: "it is an open question whether all similarities expressible by MaxSim could be exactly expressed or closely approximated by a sparse infinite-dimension inner product." The paper establishes only the sparse-to-MaxSim direction; this converse (approximation) direction is left open. This is a niche information-retrieval / machine-learning theory problem. The same paper poses a separate open question — whether standard MaxSim is a rank-equivalent evaluator of all CNF formulas — which is on the site as a related open problem; this entry is the distinct sparse-approximation question. arXiv and web searches in December 2026 (including the October 2026 AI bulk releases) found no resolution.

## Sources

- [Quantifying and Expanding the Theoretical Capacity of Late-Interaction Retrieval Models](https://arxiv.org/abs/2607.05803)
