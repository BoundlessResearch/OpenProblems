# Non-Uniform Low-Privacy Lower Bound for Differentially Private Anonymized Histograms

## Question

In the central model of pure $\varepsilon$-differential privacy over integer partitions (anonymized histograms), let $\mathcal{I}_n$ denote the set of integer partitions $\mathbf{p} = (p_1 \ge p_2 \ge \dots \ge 0)$ of exact total size $\sum_{i \in \mathbb{N}} p_i = n$, and let $\mathcal{I}_{\le n}$ denote integer partitions of size at most $n$, where $\mathbf{p}, \mathbf{p}'$ are neighboring iff $\|\mathbf{p} - \mathbf{p}'\|_1 \le 1$.

In the low-privacy regime ($\varepsilon > 1$), does the $\Omega(\sqrt{n}/e^{\varepsilon})$ expected $\ell_1$-error lower bound still hold when a pure $\varepsilon$-DP algorithm is only required to achieve its error guarantee on exact-size inputs $\mathbf{p} \in \mathcal{I}_n$ (and may behave arbitrarily badly on $\mathcal{I}_{\le n - 1}$)?

## Known

- Manurangsi (*Tight Bounds for Differentially Private Anonymized Histograms*, SOSA 2022 / `arXiv:2111.03257v1`) establishes tight minimax $\ell_1$-error bounds of $\Theta(\sqrt{n \log(1/\varepsilon)/\varepsilon})$ in the high-privacy regime ($\varepsilon \le 1$, assuming $\varepsilon \ge \Omega(\log n / n)$) and $\Theta(\sqrt{n}/e^{\varepsilon})$ in the low-privacy regime ($\varepsilon > 1$) whenever the utility guarantee must hold for all $\mathbf{p} \in \mathcal{I}_{\le n}$.
- In Section 6 (*Discussion and Open Questions*, *Uniform vs Non-Uniform Lower Bound in terms of $n$*), Manurangsi observes that when the error guarantee is restricted to $\mathbf{p} \in \mathcal{I}_n$, the high-privacy bound remains tight, while a Suresh (2019)-style pair-balancing construction loses a factor of $2$ in $\varepsilon$, yielding only a lower bound of $\Omega(\sqrt{n}/e^{2\varepsilon})$ in the low-privacy regime (a polynomial separation vs. $O(\sqrt{n}/e^{\varepsilon})$ when $\varepsilon = \Theta(\log n)$).
- Manurangsi writes verbatim (preserving the source's typo $O$ for $\Omega$): *"However, the lower bound for the low-privacy regime becomes $O(\sqrt{n}/e^{2\varepsilon})$. ... It remains open whether the lower bound $O(\sqrt{n}/e^{\varepsilon})$ holds if the error bound is only required to hold for all $\mathbf{p} \in \mathcal{I}_{n}$."*
- Later work by Ghazi, Kamath, Kumar, and Manurangsi (NeurIPS 2022 / `arXiv:2210.15178v1`) studies anonymized histograms in the shuffle and pan-private models, leaving this non-uniform central-DP low-privacy lower bound open.

## Sources

- **Primary source:** Pasin Manurangsi (2021/2022), *Tight Bounds for Differentially Private Anonymized Histograms*, SOSA 2022 / `arXiv:2111.03257v1`, Sections 1, 2, and 6 ([arXiv:2111.03257](https://arxiv.org/abs/2111.03257)).
- **Follow-up context:** Badih Ghazi, Pritish Kamath, Ravi Kumar, and Pasin Manurangsi (2022), *Anonymized Histograms in Intermediate Privacy Models*, NeurIPS 2022 ([arXiv:2210.15178](https://arxiv.org/abs/2210.15178)).
