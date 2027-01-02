# Strict Separation Between Edge-Weighted and Buyer-Weighted Online Stochastic Matching

## Question

In the Poisson-arrival online weighted stochastic bipartite matching model, does the inequality $C^{*} \le C_{\mathrm{B}}$ between the optimal competitive ratio for arbitrary edge weights ($C^{*}$) and the optimal competitive ratio for buyer weights ($C_{\mathrm{B}}$) hold strictly ($C^{*} < C_{\mathrm{B}}$), or does $C^{*} = C_{\mathrm{B}}$?

## Known

Consider the canonical Poisson-arrival model of online weighted stochastic bipartite matching. There are $m$ offline jobs indexed by $[m] = \{1, \dots, m\}$, and finitely many online buyer types $a$ arriving on the time horizon $[0, 1]$ according to independent homogeneous Poisson processes of known rates $\lambda_{a} > 0$. Matching an arriving buyer of type $a$ to an available offline job $i \in [m]$ yields a nonnegative weight $w_{ia} \ge 0$ (without free disposal); the decision is irrevocable and must be made upon arrival, and the algorithm's expected total weight is compared against the expected offline maximum-weight matching $\mathbb{E}[\mathrm{OPT}]$.

Let $C_{\mathrm{B}}$ denote the optimal competitive ratio achievable by online algorithms over all finite instances with **buyer weights** (also called vertex-weighted arrivals, where every eligible edge incident to an arriving buyer type $a$ carries the same weight $w_{a}$), and let $C^{*}$ denote the optimal competitive ratio over all finite instances with **arbitrary edge weights** $w_{ia} \ge 0$. An instance is **exchangeable** if permuting the offline jobs $[m]$ leaves the arrival law (including edge weights) unchanged.

In `arXiv:2612.37654v1` (Section 1.1, Table 1, Eq. (1), and Sections 2-5), Feldman and Molina narrow the gap across all weighted variants to less than $9 \times 10^{-4}$ while proving the first separation between exchangeable and non-exchangeable instances:
- **Theorem 1.1 (General edge weights)**: there exists an $\alpha$-competitive online algorithm for arbitrary edge weights and arbitrary neighborhoods, where $\alpha \simeq 0.70042$ is the unique root of $\int_{0}^{1} S_{\alpha}(t)\,dt = \alpha$ for the integral equation $S_{c}(t) = 1 - \int_{0}^{1} \big(c - \int_{0}^{t} \min\{1, S_{c}(s)/q\}\,ds\big)_{+}\,dq$.
- **Theorems 1.2 and 1.3 (Exchangeable buyer and edge weights)**: exchangeable buyer-weighted and exchangeable edge-weighted instances share the exact same optimal competitive ratio $\gamma \simeq 0.70131$ (characterized by Eq. (12) using buyer lists of degrees $1, 2, 3, 4, 73$ together with flexible and rare private buyers), with finite-market bounds $10^{-6}/\sqrt{m} \le e_{m}^{\mathrm{E}} - \gamma \le e_{m}^{\mathrm{B}} - \gamma \le 1/\sqrt{m}$.
- **Theorem 1.4 (Non-exchangeable separation)**: there exists a finite buyer-weighted instance with two job populations on which every online algorithm achieves competitive ratio strictly below $\gamma$, establishing the chain of inequalities (Eq. (1)):
$$\alpha \le C^{*} \le C_{\mathrm{B}} < \gamma.$$
- **Corollary 1.5**: for $n$ i.i.d. arrivals, as $n \to \infty$ the optimal competitive ratios converge to the same Poisson ratios.

While the unweighted problem has optimal ratio $1 - e^{1-e} \simeq 0.8206$ for both exchangeable and general instances, and exchangeable instances satisfy $e^{\mathrm{E}} = e^{\mathrm{B}} = \gamma$, Theorem 1.4 breaks exchangeability symmetry for buyer weights while leaving open whether arbitrary edge weights are strictly harder than buyer weights in the general non-exchangeable model.

Primary source open-problem quote: > "Whether it is strict remains open."

## Sources

- [Online Weighted Stochastic Matching: Nearly Tight Bounds and Separations (arXiv:2612.37654)](https://arxiv.org/abs/2612.37654)
