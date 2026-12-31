# Existence of Explicit Superpolynomial-Size Evasive Sets Against Polynomial-Size Circuit-Samplable Distributions

## Question

A distribution $D$ over $\{0, 1\}^n$ is a **size-$s$ distribution** if it is the output distribution $C(U_m)$ of a multi-output Boolean circuit $C$ of size at most $s$ fed with uniform random bits $U_m$. Given a set $H \subseteq \{0, 1\}^n$, a distribution $D$ **$ (\varepsilon, k) $-misses** $H$ if there exists a subset $H^* \subseteq \{0, 1\}^n$ of size $|H^*| \le k$ such that
$$\Pr_{x \sim D}[x \in H \setminus H^*] < \varepsilon.$$
A set $H \subseteq \{0, 1\}^n$ **$ (\varepsilon, k) $-evades** all size-$s$ distributions if every size-$s$ distribution $(\varepsilon, k)$-misses $H$.

**Open Problem (Conjecture 11 of Blanc, Koch, Lange, Strassle, and Tan, ITCS 2026):** Does there exist a family of sets $H_n \subseteq \{0, 1\}^n$ satisfying all three of the following properties?
1. **Explicit:** Membership in $H_n$ ($x \mapsto \mathbf{1}[x \in H_n]$) is computed by a polynomial-size Boolean circuit.
2. **Large:** $|H_n| = n^{\omega(1)}$ (superpolynomial in $n$).
3. **Evasive:** $H_n$ $(\varepsilon, k)$-evades all size-$s$ distributions for all $s = \mathrm{poly}(n)$ and $\varepsilon = 1/\mathrm{poly}(n)$, where $k \le \mathrm{poly}(s, 1/\varepsilon)$.

## Known

From the source abstract (arXiv:2512.01276):

> "The standard definition of PAC learning (Valiant 1984) requires learners to succeed under all distributions -- even ones that are intractable to sample from."


- **Non-explicit existence (Lemma 10 of Blanc et al., ITCS 2026):** Using the probabilistic method, for any $\delta \ge 2^{-n}$ there exists a $\delta$-dense set $H \subseteq \{0, 1\}^n$ that $(\varepsilon, O((s \log s)/\varepsilon))$-evades all size-$s$ distributions for all $s \ge n$ and $\varepsilon \ge 4\delta$. This suffices to prove an unconditional *statistical* (sample-complexity) separation between samplable PAC learning and standard PAC learning (Theorem 1).
- **Computational separation of samplable PAC learning (Theorem 2):** Assuming both the existence of one-way functions and Conjecture 11, there exists a concept class of polynomial-size circuits that is learnable in polynomial time in samplable PAC learning yet requires superpolynomial time in standard PAC learning.
- **Complexity implications and oracle evidence:** Blanc et al. show that Conjecture 11 implies $\mathrm{P} \neq \mathrm{NP}$ (so an unconditional proof must overcome major circuit lower-bound barriers), and that Conjecture 11 holds relative to a random oracle, even when the sampling circuit is allowed unit-time membership queries to $H$.

## Sources

- Guy Blanc, Caleb Koch, Jane Lange, Carmen Strassle, and Li-Yang Tan, *"Samplability Makes Learning Easier"*, 17th Innovations in Theoretical Computer Science Conference (ITCS 2026), LIPIcs Vol. 362, Article 20, pp. 20:1–20:12 (Conjecture 11). [https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.20/LIPIcs.ITCS.2026.20.pdf](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/LIPIcs.ITCS.2026.20/LIPIcs.ITCS.2026.20.pdf)
- Guy Blanc, Caleb Koch, Jane Lange, Carmen Strassle, and Li-Yang Tan, *"Samplability makes learning easier"*, `arXiv:2512.01276v1` [cs.CC], December 1, 2025. [https://arxiv.org/abs/2512.01276](https://arxiv.org/abs/2512.01276)
