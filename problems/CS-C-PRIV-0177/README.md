# Avoiding the Exponential-in-n Error Penalty for Unknown-Size DP Anonymized Histograms When n = o(epsilon)

## Question

In the differentially private (DP) **anonymized histogram** (equivalently, **integer partition**) problem over an unbounded universe, a dataset of $n$ users induces a non-increasing sequence of bucket counts $\mathbf{p} = (p_1, p_2, \dots) \in \mathcal{I}$ with $p_1 \ge p_2 \ge \cdots \ge 0$ and $\sum_{i \ge 1} p_i = n$, where neighboring datasets satisfy $\|\mathbf{p} - \mathbf{p}'\|_1 \le 1$ (adding or removing one user). An $\varepsilon$-DP randomized mechanism $\mathcal{A}$ receives $\mathbf{p}$ **without** being given $n$ or any upper bound on $\sum_i p_i$ in advance, and outputs an estimate $\hat{\mathbf{p}}$ minimizing the expected $\ell_1$-error $\mathbb{E}[\|\hat{\mathbf{p}} - \mathbf{p}\|_1]$.

Manurangsi (`arXiv:2111.03257v1`, Appendix B) extends the low-privacy algorithm to the unknown-$n$ setting ($\varepsilon \ge 2$) with expected $\ell_1$-error $O(\sqrt{n}/e^\varepsilon) + \exp(-\Omega(n))$, which is dominated by $O(\sqrt{n}/e^\varepsilon)$ whenever $n \ge \Theta(\varepsilon)$. Can the additive $\exp(-\Omega(n))$ error term be avoided—for example, achieving expected $\ell_1$-error $O(\sqrt{n}/e^\varepsilon)$—in the regime $n = o(\varepsilon)$?

## Known

From the source abstract (arXiv:2111.03257):

> "In this note, we consider the problem of differentially privately (DP) computing an anonymized histogram, which is defined as the multiset of counts of the input dataset (without bucket labels)."


- When an upper bound $n$ on $\sum_i p_i$ is known to the algorithm, Manurangsi (*Tight Bounds for Differentially Private Anonymized Histograms*, `arXiv:2111.03257v1`, November 2021) establishes tight $\ell_1$-error bounds up to constant factors in the central DP model: $\Theta(\sqrt{n}/e^\varepsilon)$ in the low-privacy regime ($\varepsilon \ge 1$, matching Suresh's lower bound `arXiv:1910.03553v2`) and $\Theta(\sqrt{n \log(1/\varepsilon)/\varepsilon})$ in the high-privacy regime ($\Omega(\log n / n) \le \varepsilon < 1$, matching Suresh's upper bound).
- In Appendix B of `arXiv:2111.03257v1`, Manurangsi handles unknown dataset size for $\varepsilon \ge 2$ by spending a constant privacy budget of $1$ to sample $\hat{n} \leftarrow n + \mathrm{Geo}(1/e)$, setting $n' = 2\max\{1, \hat{n}\}$, and running the known-size algorithm with privacy parameter $\varepsilon - 1$ and bound $n'$. The $\exp(-\Omega(n))$ penalty arises from the tail event $n' < n$ (where the error can be $O(n)$).
- When $n \ge \Theta(\varepsilon)$, $\exp(-\Omega(n)) = O(\sqrt{n}/e^\varepsilon)$, so the penalty is absorbed into the optimal rate; in Section 6, Manurangsi notes it remains open whether the $\exp(-\Omega(n))$ term can be avoided when $n = o(\varepsilon)$.
- Subsequent work by Ghazi, Kamath, Kumar, and Manurangsi (`arXiv:2210.15178v1`, October 2022) studied anonymized histograms in the shuffle and pan-privacy models without resolving the central pure-DP unknown-$n$ $n = o(\varepsilon)$ question.
- Distinct companion open question from the same paper (`arXiv:2111.03257v1`, Section 6): whether the $\Omega(\sqrt{n}/e^\varepsilon)$ low-privacy lower bound still holds when utility is required only for fixed-size partitions $\mathbf{p} \in \mathcal{I}_n$ rather than all $\mathbf{p} \in \mathcal{I}_{\le n}$.

## Sources

- Pasin Manurangsi (2021), *Tight Bounds for Differentially Private Anonymized Histograms* ([arXiv:2111.03257v1](https://arxiv.org/abs/2111.03257)), Section 6 and Appendix B.
- Badih Ghazi, Pritish Kamath, Ravi Kumar, and Pasin Manurangsi (2022), *Anonymized Histograms in Intermediate Privacy Models* ([arXiv:2210.15178v1](https://arxiv.org/abs/2210.15178)).
- Ananda Theertha Suresh (2019 / 2020), *Differentially private anonymized histograms* ([arXiv:1910.03553v2](https://arxiv.org/abs/1910.03553)).
