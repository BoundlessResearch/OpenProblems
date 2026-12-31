# Constant-Factor Equivalence Between Partial Mixing Time and Large-Hit Mixing Time for Multiple Random Walks on Graphs

## Question

Consider a lazy random walk on a finite connected undirected graph $G = (V, E)$ with stationary distribution $\pi$ and separation distance $s(t) = \max_{u, v \in V} \bigl(1 - P^t(u, v)/\pi(v)\bigr)$. To characterize worst-case cover times of $k$ independent random walks on $G$, Rivera, Sauerwald, and Sylvester (ICALP 2021) introduce two relaxed notions of mixing time for any $1 \le \tilde{k} < k$:

1. The **partial mixing time** (via strong stationary times / separation distance):
   $$t_{\mathrm{mix}}^{(\tilde{k}, k)}(G) \coloneqq \inf\bigl\{t \ge 1 : s(t) \le 1 - \tilde{k}/k\bigr\}.$$
2. The **large-hit mixing time** (the multiple-walk analogue of hitting times of large sets):
   $$t_{\mathrm{large\text{-}hit}}^{(\tilde{k}, k)}(G) \coloneqq \min\Bigl\{t \ge 1 : \min_{u \in V,\, S \subseteq V :\, \pi(S) \ge 1/4} \mathbb{P}_u[\tau_S \le t] \ge \tilde{k}/k\Bigr\},$$
   where $\tau_S$ is the first hitting time of $S$.

**Open Problem (Rivera, Sauerwald, and Sylvester, ICALP 2021, Section 4.1):** Are the two multiple-walk mixing times $t_{\mathrm{mix}}^{(\tilde{k}, k)}(G)$ and $t_{\mathrm{large\text{-}hit}}^{(\tilde{k}, k)}(G)$ equivalent up to universal constant factors (analogous to the Peres–Sousi / Oliveira equivalence between mixing time and hitting times of large sets for a single reversible Markov chain)?

## Known

From the source abstract (arXiv:2011.07893):

> "Random walks on graphs are an essential primitive for many randomised algorithms and stochastic processes."


- **Single-walk equivalence (Peres–Sousi 2015; Oliveira 2012):** For a single lazy reversible Markov chain, the total-variation mixing time $t_{\mathrm{mix}}(\alpha)$ and the worst-case hitting time of sets of stationary measure at least $\alpha$, $t_H(\alpha) = \max_{u,\, \pi(S) \ge \alpha} \mathbb{E}_u[\tau_S]$, are equivalent up to constants depending only on $\alpha$.
- **Partial progress in one direction (Lemma 15 of Rivera, Sauerwald, and Sylvester, ICALP 2021):** For every graph $G$ and every $1 \le \tilde{k} < k/4$,
  $$t_{\mathrm{large\text{-}hit}}^{(\tilde{k}, k)} \le t_{\mathrm{mix}}^{(4\tilde{k}, k)} + 1 \le 2\, t_{\mathrm{mix}}^{(4\tilde{k}, k)}.$$
- **Shared bounds in terms of single-walk mixing time (Lemmas 12 and 14):** Both $t_{\mathrm{mix}}^{(\tilde{k}, k)}$ and $t_{\mathrm{large\text{-}hit}}^{(\tilde{k}, k)}$ satisfy $\Omega\bigl(\frac{\tilde{k}}{k} t_{\mathrm{mix}}\bigr)$ as a lower bound and $O\bigl(t_{\mathrm{mix}} \log \frac{k}{k - \tilde{k}}\bigr)$ as an upper bound.
- **Role in multiple-walk cover times (Section 4.2):** $t_{\mathrm{mix}}^{(\tilde{k}, k)}$ governs the authors' general upper bound on worst-case $k$-walk cover time $t_{\mathrm{cov}}^{(k)} \le 16 \min_{1 \le \tilde{k} < k} \max\bigl(t_{\mathrm{mix}}^{(\tilde{k}, k)}, t_{\mathrm{cov}}^{(\tilde{k})}(\pi)\bigr)$, while $t_{\mathrm{large\text{-}hit}}^{(\tilde{k}, k)}$ governs the matching lower bound. Establishing constant-factor equivalence between the two notions would tighten the characterization of worst-case multiple-walk cover times across all graphs.

## Sources

- Nicolás Rivera, Thomas Sauerwald, and John Sylvester, *"Multiple Random Walks on Graphs: Mixing Few to Cover Many"*, 48th International Colloquium on Automata, Languages, and Programming (ICALP 2021), LIPIcs Vol. 198, Article 107, pp. 107:1–107:16 (Section 4.1). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol198-icalp2021/LIPIcs.ICALP.2021.107/LIPIcs.ICALP.2021.107.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol198-icalp2021/LIPIcs.ICALP.2021.107/LIPIcs.ICALP.2021.107.pdf)
- Nicolás Rivera, Thomas Sauerwald, and John Sylvester, *"Multiple random walks on graphs: mixing few to cover many"*, Combinatorics, Probability and Computing 32(4):594–637 (2023); `arXiv:2011.07893`. [https://arxiv.org/abs/2011.07893](https://arxiv.org/abs/2011.07893)
