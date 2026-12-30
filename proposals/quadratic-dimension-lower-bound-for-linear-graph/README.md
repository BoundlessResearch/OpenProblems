# Quadratic Dimension Lower Bound for Linear Graph Connectivity Sketches with Polynomially Bounded Entries

## Question
Let $\mathcal{S} \in \mathbb{Z}^{m \times \binom{n}{2}}$ be an integer linear sketching matrix with entries bounded in magnitude by $\mathrm{poly}(n)$. Suppose that for any two $n$-vertex simple graphs $G$ and $G'$, $\mathcal{S}\mathbf{1}_G \neq \mathcal{S}\mathbf{1}_{G'}$ whenever exactly one of $G$ and $G'$ is connected (where $\mathbf{1}_G \in \{0,1\}^{\binom{n}{2}}$ is the edge-indicator vector of $G$). Must the sketch dimension satisfy $m = \widetilde{\Omega}(n^2)$?

## Known
Khanna, Putterman, and Sudan (arXiv:2611.06626, November 2026) prove an $\widetilde{\Omega}(n^{3/2})$ measurement lower bound when $\mathcal{S}$ is restricted to be a *vertex-incidence linear sketch* (each row supported on edges incident to a single vertex), and prove an $\widetilde{\Omega}(n^{3/2})$ bit lower bound and an $\widetilde{O}(n^{7/4})$ bit upper bound for unrestricted non-linear deterministic one-way connectivity sketches. For arbitrary (non-vertex-incidence) linear sketches with polynomially bounded entries, closing the gap between $\widetilde{\Omega}(n^{3/2})$ and $\widetilde{\Omega}(n^2)$ remains open (Conjecture 1.10). Note that Holm and Lolck (arXiv:2611.32155, November 2026) give $n/3 + 3\log_2 n$ bits per vertex in the non-linear distributed vertex-sketching model, which does not yield a linear sketching matrix $\mathcal{S}$.

In the primary source ([arXiv:2611.06626](https://arxiv.org/abs/2611.06626)), the authors state verbatim: "This question is at the heart of designing deterministic dynamic streaming algorithms for graph connectivity."

## Sources
- Sanjeev Khanna, Aaron Putterman, and Madhu Sudan, *Deterministic Connectivity Sketches Under Edge Deletions*, arXiv:2611.06626v1 (November 2026), Section 1.5, Conjecture 1.10 (`https://arxiv.org/abs/2611.06626`).
