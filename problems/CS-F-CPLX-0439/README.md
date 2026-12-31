# Does the m -> infinity Limit of the Multi-Overlap Gap Property Threshold Mark the Algorithmic Threshold for the Symmetric Binary Perceptron?

## Question

In the Gaussian Symmetric Binary Perceptron (SBP) model at constraint density $\alpha > 0$ and margin $\kappa > 0$, draw $M = \lfloor \alpha n \rfloor$ i.i.d. standard Gaussian disorder vectors $X_1, \dots, X_M \sim \mathcal{N}(0, I_n)$ and consider the solution set
$$S_\alpha(\kappa) = \left\{\sigma \in \{-1, +1\}^n : |\langle X_i, \sigma \rangle| \le \kappa\sqrt{n} \text{ for all } 1 \le i \le M\right\}.$$
The sharp satisfiability threshold is $\alpha_c(\kappa) = -1 / \log_2 \mathbb{P}(|Z| \le \kappa)$ ($Z \sim \mathcal{N}(0, 1)$). For each integer $m \ge 2$, let $\mathcal{S}_\kappa(\beta, \eta, m, \alpha, \{0\})$ be the set of $m$-tuples $(\sigma^{(1)}, \dots, \sigma^{(m)}) \in S_\alpha(\kappa)^m$ whose pairwise normalized overlaps satisfy $n^{-1}\langle \sigma^{(a)}, \sigma^{(b)}\rangle \in [\beta - \eta, \beta]$ for all $a \neq b$. Define the $m$-Overlap Gap Property ($m$-OGP) threshold and its $m \to \infty$ limit:
$$\alpha_m^*(\kappa) := \inf\left\{\alpha \in [0, \alpha_c(\kappa)] : \exists\, 0 < \eta < \beta < 1,\ \liminf_{n\to\infty} \mathbb{P}\big[\mathcal{S}_\kappa(\beta, \eta, m, \alpha, \{0\}) = \varnothing\big] = 1\right\}, \qquad \alpha_\infty^*(\kappa) := \lim_{m\to\infty} \alpha_m^*(\kappa).$$

Does $\alpha_\infty^*(\kappa)$ sharply mark the polynomial-time algorithmic threshold for finding an SBP solution at small $\kappa$? Specifically (Conjecture 3.7): for every $\varepsilon > 0$, does there exist $\kappa^*(\varepsilon) > 0$ such that for all $0 < \kappa \le \kappa^*(\varepsilon)$, no polynomial-time search algorithm succeeds w.h.p. when $(1 + \varepsilon)\alpha_\infty^*(\kappa) < \alpha < \alpha_c(\kappa)$, while a polynomial-time search algorithm succeeds w.h.p. whenever $0 < \alpha < (1 - \varepsilon)\alpha_\infty^*(\kappa)$?

> "Our analysis shows that the $m$-OGP threshold (a) is well below the satisfiability threshold; and (b) matches the best known algorithmic threshold up to logarithmic factors as $m \to \infty$. We then prove that the $m$-OGP rules out the class of stable algorithms for the SBP above this threshold. We conjecture that the $m \to \infty$ limit of the $m$-OGP threshold marks the algorithmic threshold for the problem."
> — David Gamarnik, Eren C. Kızıldağ, Will Perkins, and Changji Xu, *Algorithms and Barriers in the Symmetric Binary Perceptron Model* (FOCS 2022, `arXiv:2203.15667v1`, Abstract, Conjecture 1.6, and Conjecture 3.7).

The formalization in [DB979.lean](../../Boundless/Problems/Curated/DB979.lean) defines the Gaussian disorder product measure [`disorderMeasure`](../../Boundless/Problems/Curated/DB979.lean#L89), SBP solutions [`SBPSolutions`](../../Boundless/Problems/Curated/DB979.lean#L63), $m$-OGP tuple sets [`mOGPSet`](../../Boundless/Problems/Curated/DB979.lean#L73), the satisfiability and $m$-OGP thresholds [`alphaC`](../../Boundless/Problems/Curated/DB979.lean#L100), [`alphaMStar`](../../Boundless/Problems/Curated/DB979.lean#L107), and [`alphaInfStar`](../../Boundless/Problems/Curated/DB979.lean#L120), uniform bit-oracle PPT search algorithms [`SBPSearchAlg`](../../Boundless/Problems/Curated/DB979.lean#L223) and [`searchSuccessProb`](../../Boundless/Problems/Curated/DB979.lean#L262), Conjecture 3.7 [`SBPOGPAlgorithmicThreshold`](../../Boundless/Problems/Curated/DB979.lean#L279), and sanity lemmas [`sanity_overlap_self`](../../Boundless/Problems/Curated/DB979.lean#L292), [`sanity_searchSuccessProb_le_one`](../../Boundless/Problems/Curated/DB979.lean#L305), and [`sanity_zeroFuelAlg_prob_zero`](../../Boundless/Problems/Curated/DB979.lean#L318).

## Known

From the source abstract (arXiv:2203.15667):

> "The symmetric binary perceptron ($\texttt{SBP}$) exhibits a dramatic statistical-to-computational gap: the densities at which known efficient algorithms find solutions are far below the threshold for the existence of solutions."


- Aubin, Perkins, and Zdeborová (2019), Perkins and Xu (2021), and Abbe, Li, and Sly (2021) established the sharp satisfiability threshold $\alpha_c(\kappa)$ (which scales as $\Theta(1/\log(1/\kappa))$ as $\kappa \to 0$) and showed that almost all solutions are isolated (frozen).
- Bansal and Spencer (2020) gave an efficient discrepancy-based search algorithm succeeding up to density $\Omega(\kappa^2)$ (and related online/discrepancy algorithms reach $\tilde{\Theta}(\kappa^2)$), leaving a large statistical-computational gap below $\alpha_c(\kappa)$.
- Gamarnik, Kızıldağ, Perkins, and Xu (FOCS 2022, `arXiv:2203.15667v1`) proved that the $m$-OGP holds down to $\Theta(\kappa^2 \log(1/\kappa))$ (matching the best known algorithmic scaling up to logarithmic factors) and rules out all stable algorithms above $\alpha_m^*(\kappa)$.
- Subsequent 2024–2026 work (`arXiv:2412.03511`, `arXiv:2604.19712`, `arXiv:2607.27000`) has further investigated OGP barriers, branching OGP, and discrepancy/online algorithms for the SBP, while determining whether $\alpha_\infty^*(\kappa)$ is the true polynomial-time algorithmic threshold remains open.

## Sources

- David Gamarnik, Eren C. Kızıldağ, Will Perkins, and Changji Xu, *Algorithms and Barriers in the Symmetric Binary Perceptron Model*, FOCS 2022, `arXiv:2203.15667v1` [cs.CC], Mar 2022, https://arxiv.org/abs/2203.15667.
