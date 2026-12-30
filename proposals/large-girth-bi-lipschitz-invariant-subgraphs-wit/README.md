# Large-Girth Bi-Lipschitz Invariant Subgraphs with Vanishing Percolation on Transitive Graphs of Cost 1

## Question

Let $G$ be a locally finite, infinite, vertex-transitive graph of cost $1$ (in particular, a Cayley graph of a finitely generated group $\mathbb{G}$ of cost $1$). Does there necessarily exist a sequence of $\mathrm{Aut}(G)$-invariant (respectively $\mathbb{G}$-invariant) random spanning subgraphs $T_n \subset G$ ($G_k \subset G$) that are bi-Lipschitz equivalent to $G$ (each edge of $G$ is connected in $T_n$ by a path of bounded length), have girth tending to infinity, and satisfy $\lim_{n \to \infty} p_c(T_n) = 1$ for Bernoulli bond percolation? Does this hold at least when $G$ is amenable?

## Known

- In *On percolation critical probabilities and unimodular random graphs* (*Electron. J. Probab.* 22(106):1–26, 2017; `arXiv:1609.07043v3`), Dorottya Beringer, Gábor Pete, and Ádám Timár prove that if $G$ is a transitive graph with sub-exponential volume growth, then there exists a sequence of invariant random spanning subgraphs $G_k \subset G$ that are bi-Lipschitz equivalent to $G$, have girth at least $k + 2$, locally converge to an invariant random spanning tree $\mathcal{T}$ with at most two ends, and satisfy $\lim_{k \to \infty} p_c(G_k) = 1$ (Corollary 4.1).
- The existence of such a sequence $G_k$ does not require amenability: Example 4.2 constructs invariant bi-Lipschitz spanning subgraphs $G_k \subset \mathbb{T}_3 \times \mathbb{Z}$ with $p_c(G_k) \to 1$. Conversely, Lemma 4.3 proves that if a Cayley graph $\Gamma$ of a finitely generated group $\mathbb{G}$ admits a sequence of $\mathbb{G}$-invariant connected spanning subgraphs $G_k \subset \Gamma$ with $p_c(G_k) \to 1$, then the cost of $\Gamma$ (and hence of $\mathbb{G}$) equals $1$.
- The converse remains open (Abstract and Section 4, Question 4.4 of `arXiv:1609.07043v3`, and still noted as open on Gábor Pete's webpage). Notably, the class of groups of cost $1$ contains all infinite amenable groups, direct products $\mathbb{G} \times \mathbb{Z}$, $\mathrm{SL}(d, \mathbb{Z})$ for $d \ge 3$, and—by Hutchcroft–Pete (2020) and `arXiv:2506.19454v2` (2025)—all infinite Kazhdan Property (T) groups and unimodular random graphs with Property (T). A related open sub-question for amenable Cayley graphs asks whether there always exists an invariant random spanning subtree of subexponential growth or an invariant random Hamiltonian path (Section 4, Question 4.5).

In the primary source ([arXiv:1609.07043](https://arxiv.org/abs/1609.07043)), the authors state verbatim: "It remains open whether this holds whenever the transitive graph has cost 1."

## Sources

- Dorottya Beringer, Gábor Pete, and Ádám Timár (2017), *On percolation critical probabilities and unimodular random graphs*, *Electron. J. Probab.* 22(106):1–26 ([arXiv:1609.07043v3](https://arxiv.org/abs/1609.07043)), Abstract and Section 4 (Question 4.4).
