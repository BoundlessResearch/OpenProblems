# Repetition Threshold for Rich Words Over Alphabets of Size at Least Five

## Question

A finite word $w$ of length $n$ over an alphabet $\Sigma_k$ of size $k$ is *rich* (palindrome-rich) if it contains $n$ distinct nonempty palindromic factors (equivalently $n + 1$ palindromic factors including the empty word). An infinite word $\mathbf{w} \in \Sigma_k^\omega$ is rich if every finite factor of $\mathbf{w}$ is rich. Let $\mathrm{RT}(\mathcal{C}_k)$ denote the repetition threshold of the class $\mathcal{C}_k$ of $k$-ary infinite rich words — the infimum of all real exponents $t$ such that some $\mathbf{w} \in \mathcal{C}_k$ avoids all $t$-powers (or equivalently $r$-powers for $r \ge t$).

For $m \ge 2$, define the morphism $\varphi_m : \{0, \dots, m - 1\}^* \to \{0, \dots, m - 1\}^*$ by
$$\varphi_m(i) = 0(i+1) \quad (0 \le i \le m - 2), \qquad \varphi_m(m - 1) = 0(m-1)(m-1),$$
and let $\mathbf{u}_m = \lim_{n \to \infty} \varphi_m^n(0)$ be its fixed point, with asymptotic critical exponent $E^*(\mathbf{u}_m) = \limsup_{|v| \to \infty,\, v \in \mathcal{L}(\mathbf{u}_m)} \frac{|v|}{\operatorname{per}(v)}$.

Does Conjecture 1.1 of Dvořáková, Mol, and Pelantová (`arXiv:2611.13676v1`) hold for all alphabet sizes $k \ge 5$, namely:
$$\forall k \ge 5,\qquad \mathrm{RT}(\mathcal{C}_k) = E^*(\mathbf{u}_{2k - 1})\,?$$

## Known

- **$k = 2$ (Currie, Mol, and Rampersad, *DMTCS* 2020; `arXiv:1908.03169v4`):** Resolved Vesti's binary rich-word conjecture (posed via Baranwal–Shallit), proving $\mathrm{RT}(\mathcal{C}_2) = 2 + \sqrt{2}/2 \approx 2.7071$.
- **$k = 3$ (Currie, Mol, and Peltomäki, *Electron. J. Combin.* 2025; `arXiv:2409.12068v2`):** Determined the ternary rich-word repetition threshold $\mathrm{RT}(\mathcal{C}_3) = 1 + \frac{1}{3 - \mu} \approx 2.25876324$, where $\mu$ is the real root of $x^3 - 2x^2 - 1 = 0$.
- **Asymptotic limit and general conjecture (Dvořáková and Pelantová, `arXiv:2509.06104` / *EJC* 2026):** Proved that $\lim_{k \to \infty} \mathrm{RT}(\mathcal{C}_k) = 2$ and conjectured that $\mathrm{RT}(\mathcal{C}_k) = E^*(\mathbf{u}_{2k - 1})$ for all $k \ge 2$.
- **$k = 4$ (Dvořáková, Mol, and Pelantová, `arXiv:2611.13676v1`, November 2026):** Using automated structure theorems built on the Compatibility Lemma, established $\mathrm{RT}(\mathcal{C}_4) = E^*(\mathbf{u}_7) \approx 2.1197196907$. All alphabet sizes $k \ge 5$ remain open.

From the abstract of arXiv:2611.13676: "We conjecture that a similar situation holds for all $d\geq 2$, and prove this for the first unknown case $d=4$."

## Lean statement

Formalized in [SE961.lean](../../Boundless/Problems/Curated/SE961.lean) via:

- [`phiLetter`](../../Boundless/Problems/Curated/SE961.lean#L56-L57), [`phi`](../../Boundless/Problems/Curated/SE961.lean#L60-L62), [`iteratePhi`](../../Boundless/Problems/Curated/SE961.lean#L65-L67), and [`uWord`](../../Boundless/Problems/Curated/SE961.lean#L160-L161) defining $\varphi_m$ and its total infinite fixed-point word $\mathbf{u}_m : \mathbb{N} \to \operatorname{Fin} m$ (backed by [`iteratePhi_seed_length_gt`](../../Boundless/Problems/Curated/SE961.lean#L108-L113) and [`iteratePhi_prefix_succ`](../../Boundless/Problems/Curated/SE961.lean#L149-L157));
- [`nonemptyPalFactors`](../../Boundless/Problems/Curated/SE961.lean#L170-L173), [`IsRichWord`](../../Boundless/Problems/Curated/SE961.lean#L177-L178), and [`IsRichInfWord`](../../Boundless/Problems/Curated/SE961.lean#L185-L186) defining palindrome-rich finite and infinite $k$-ary words;
- [`HasFactorAtPeriodLen`](../../Boundless/Problems/Curated/SE961.lean#L191-L193), [`AvoidsFracPower`](../../Boundless/Problems/Curated/SE961.lean#L196-L197), [`repThresholdRich`](../../Boundless/Problems/Curated/SE961.lean#L200-L201), [`maxExpFromLen`](../../Boundless/Problems/Curated/SE961.lean#L204-L205), and [`asympCritExp`](../../Boundless/Problems/Curated/SE961.lean#L208-L209) defining $\mathrm{RT}(\mathcal{C}_k)$ and $E^*(\mathbf{u}_{2k-1})$ via `Filter.limsup`;
- [`RichWordRepetitionThresholdConjecture`](../../Boundless/Problems/Curated/SE961.lean#L214-L215) asserting $\forall k \ge 5,\; \mathrm{RT}(\mathcal{C}_k) = E^*(\mathbf{u}_{2k-1})$.
- Sanity theorems prove [`iteratePhi_seed_length_gt`](../../Boundless/Problems/Curated/SE961.lean#L108-L113), [`iteratePhi_prefix_succ`](../../Boundless/Problems/Curated/SE961.lean#L149-L157), [`richWord_ternary_010`](../../Boundless/Problems/Curated/SE961.lean#L220-L249), and [`not_richWord_ternary_0120`](../../Boundless/Problems/Curated/SE961.lean#L252-L282).

## Sources

- Ľubomíra Dvořáková, Lucas Mol, and Edita Pelantová, *An automated approach to structure theorems for minimally repetitive rich words*, [arXiv:2611.13676](https://arxiv.org/abs/2611.13676) (v1, November 2026, Conjecture 1.1).
- Ľubomíra Dvořáková and Edita Pelantová, *The limit of repetition thresholds of rich sequences*, [arXiv:2509.06104](https://arxiv.org/abs/2509.06104) (September 2025 / *Electron. J. Combin.* 2026, Conjecture 3).
- James D. Currie, Lucas Mol, and Jarkko Peltomäki, *The repetition threshold for ternary rich words*, [arXiv:2409.12068](https://arxiv.org/abs/2409.12068) (v2, May 2025 / *Electron. J. Combin.* 32(2) #P2.55).
- James D. Currie, Lucas Mol, and Narad Rampersad, *The repetition threshold for binary rich words*, [arXiv:1908.03169](https://arxiv.org/abs/1908.03169) (v4, February 2020 / *Discrete Math. Theor. Comput. Sci.* 22:1 #6).
