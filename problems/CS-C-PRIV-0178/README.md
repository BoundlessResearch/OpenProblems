# Inferential-Privacy Guarantees for Approximate Forms of Network Differential Privacy

## Question

Let $\mathcal{G}_n$ be the set of undirected, unattributed binary graphs $G = ([n], E)$ on $n$ vertices with valid edge set $\mathcal{I}_V$, and let $\sigma_{ij}$ denote the edge-presence predicate $\{i,j\} \in E$, with single-edge secret set $\mathcal{S} = \{\sigma_{ij}, \neg\sigma_{ij} : \{i,j\} \in \mathcal{I}_V\}$ and discriminative pairs $\mathcal{S}_{\mathrm{pairs}} = \{(\sigma_{ij}, \neg\sigma_{ij}) : \{i,j\} \in \mathcal{I}_V\}$.

Suppose a randomized network release mechanism $\mathcal{M} : \mathcal{G}_n \to \mathrm{range}(\mathcal{M})$ satisfies an **approximate** form of edge differential privacy—such as $(\varepsilon, \delta)$-edge DP, Rényi DP (RDP), zero-concentrated DP (zCDP), or $f$-edge DP (parameterized by a hypothesis-testing trade-off function $f$ between Type I and Type II errors for complete neighboring graphs $G_0 \sim_e G_1$).

1. **Exact characterization for independent-edge networks:** Under the class $\Theta_{\mathrm{ind}}$ of graph distributions with mutually independent edges, what exact inferential-privacy guarantee (in terms of an approximate Pufferfish privacy notion or an optimal adversarial hypothesis-testing trade-off function for $H_0 : \{i,j\} \in E$ vs. $H_1 : \{i,j\} \notin E$) is equivalent to $(\varepsilon, \delta)$-edge DP, RDP, zCDP, or $f$-edge DP?
2. **Tight degradation bounds under correlated network models:** For a general family $\Theta$ of correlated graph distributions—and in particular for Exponential Random Graph Models (ERGMs) $P_\theta(G = g) = \exp(\beta_\theta^\top u(g)) / \kappa(\beta_\theta)$ with bounded change statistics $\Delta_\theta(g, i, j) = u(g \cup \{i,j\}) - u(g \setminus \{i,j\})$—how does an approximate edge-DP guarantee (most naturally an $f$-edge DP trade-off function $f$ or $(\varepsilon, \delta)$-edge DP) degrade into a tight inferential-privacy guarantee for testing individual edges $(\sigma_{ij}, \neg\sigma_{ij})$?

## Known

From the source abstract (arXiv:2504.12520):

> "How do we interpret the differential privacy (DP) guarantee for network data?"


- **Pure $\varepsilon$-edge DP and adversarial hypothesis testing (Hehir, Niu, and Slavkovic, 2025):** Using Kifer and Machanavajjhala's (2014) Pufferfish framework, Hehir, Niu, and Slavkovic (Section 4, Theorems 7 and 9, Corollary 8) prove that pure $\varepsilon$-edge DP is equivalent to $\varepsilon$-Pufferfish$(\mathcal{S}_{\mathrm{full}}, \mathcal{S}_{\mathrm{pairs,full}}, \mu(\mathcal{G}_n))$ for complete neighboring graphs, and is equivalent to $\varepsilon$-Pufferfish$(\mathcal{S}, \mathcal{S}_{\mathrm{pairs}}, \Theta_{\mathrm{ind}})$ for individual edge secrets when edges are mutually independent—bounding the power of any level-$\alpha$ test of $H_0 : \{i,j\} \in E$ vs. $H_1 : \{i,j\} \notin E$ by $\beta \le e^\varepsilon \alpha$.
- **Correlated networks and ERGMs under pure $\varepsilon$-edge DP (Hehir, Niu, and Slavkovic, 2025, Lemma 10 and Corollary 11):** If a family $\Theta$ of graph distributions satisfies
  $$P_\theta(G = g \cup \{i,j\} \mid \{i,j\} \in E) \le e^\alpha P_\theta(G = g \setminus \{i,j\} \mid \{i,j\} \notin E)$$
  and the symmetric inequality for all $P_\theta \in \Theta$, $g \in \mathcal{G}_n$, and $\{i,j\} \in \mathcal{I}_V$, then any $\varepsilon$-edge DP mechanism is $(\varepsilon + \alpha)$-Pufferfish$(\mathcal{S}, \mathcal{S}_{\mathrm{pairs}}, \Theta)$. For edge-based ERGMs, this holds with
  $$\alpha = \sup_{\theta, g, i, j} \left| \beta_\theta^\top \Delta_\theta(g, i, j) - \log \frac{P_\theta(\{i,j\} \in E)}{P_\theta(\{i,j\} \notin E)} \right| \le \sup_{\theta, g, i, j} \left| 2 \beta_\theta^\top \Delta_\theta(g, i, j) \right|.$$
- **Open gap for approximate network DP (Hehir, Niu, and Slavkovic, 2025, Section 5, p. 12):** All results in Hehir et al. apply strictly to pure $\varepsilon$-DP. Generalizing these inferential-privacy theorems to approximate forms of network DP—$(\varepsilon, \delta)$-DP, zCDP, RDP, and $f$-DP—remains open. The authors highlight $f$-DP (Dong, Roth, and Su, 2022) as a natural starting point because it is directly formulated via hypothesis-testing trade-off functions, whereas $(\varepsilon, \delta)$-DP's additive slack $\delta$ is technically subtle to interpret under correlated network priors.
- **Related approximate Pufferfish work:** Information-theoretic formulations of $(\varepsilon, \delta)$-Pufferfish privacy have been studied for structured tabular databases (Nuradha and Goldfeld, 2023), and approximate Pufferfish mechanisms have been analyzed under Gaussian priors, but tight inferential-privacy translations from approximate edge DP (or $f$-edge DP) to single-edge hypothesis testing under correlated graph families such as ERGMs have not yet been established.
- **Lean 4 formalization note:** Staged prose-only; the supplied the mathematical statement (`ApproxNetworkDP`, `SC1625_OpenProblem`) encodes only unconstrained rational fields (`epsilon`, `delta`, `correlationBound`, `posteriorOddsShift`) with an existential `∃ mech, mech.posteriorOddsShift ≤ maxShift`, which is trivially satisfiable without modeling graphs, mechanisms, or hypothesis tests.

## Sources

- Jonathan Hehir, Xiaoyue Niu, and Aleksandra Slavkovic, *Interpreting Network Differential Privacy*, [`arXiv:2504.12520v1`](https://arxiv.org/abs/2504.12520) [math.ST], April 2025 (Section 4 and Section 5, "Approximate DP", p. 12).
- Jinshuo Dong, Aaron Roth, and Weijie J. Su, *Gaussian Differential Privacy*, Journal of the Royal Statistical Society: Series B, 84(1):3–37, 2022, [`arXiv:1905.02383`](https://arxiv.org/abs/1905.02383).
- Daniel Kifer and Ashwin Machanavajjhala, *Pufferfish: A Framework for Mathematical Privacy Definitions*, ACM Transactions on Database Systems, 39(1):1–36, 2014.
- Theshani Nuradha and Ziv Goldfeld, *Pufferfish Privacy: An Information-Theoretic Study*, IEEE Transactions on Information Theory, 2023, [`arXiv:2210.12612`](https://arxiv.org/abs/2210.12612).
