# Ruling Out Constant-Factor Parameterized k-Clique Approximation in n^{o(k)} Time under ETH

## Question

For a simple $n$-vertex graph $G$ and parameter $k \ge 1$, the $\alpha$-gap parameterized $k$-Clique problem ($\alpha \ge 2$) asks to distinguish whether $G$ contains a clique of size $k$ ($\omega(G) \ge k$) or has clique number strictly below $k/\alpha$ ($\omega(G) < k/\alpha$).

**Open Problem (`arXiv:2112.03983v3`, Section 7):** Assuming the Exponential Time Hypothesis (ETH), can one rule out every constant-factor ($\alpha \ge 2$) approximation algorithm for the parameterized $k$-Clique problem running in $f(k) \cdot n^{o(k)}$ time?

## Known

From the source abstract (arXiv:2112.03983):

> "The k-Clique problem is a canonical hard problem in parameterized complexity."


- Under ETH, exact parameterized $k$-Clique requires $n^{\Omega(k)}$ time (Chen, Huang, Kanj, and Xia 2006), while under Gap-ETH even $o(k)$-factor approximation requires $n^{\Omega(k)}$ time (Chalermsook et al. FOCS 2017).
- Lin (FOCS 2021) ruled out constant-factor $k$-Clique approximation in $n^{(\log k)^{o(1)}}$ time under ETH, and Karthik C. S. and Khot (`arXiv:2112.03983v3`) achieved almost-polynomial $k^{1-o(1)}$ factor inapproximability and $n^{(\log k)^{\Omega(1)}}$ ETH time lower bounds for constant-factor approximation.
- Guruswami, Lin, Ren, Sun, and Wu (`arXiv:2404.08870v2`, STOC 2025 / *J. ACM* Oct 2025) significantly improved the ETH time lower bound for constant-factor (and $k^{o(1)}$-factor) $k$-Clique approximation to $n^{k^{1-o(1)}}$. Because $k^{1-o(1)} = o(k)$, improving $n^{k^{1-o(1)}}$ all the way to $n^{\Omega(k)}$ — i.e., ruling out $n^{o(k)}$ time under ETH — remains open. (Recent unrefereed Oct 2026 preprints claiming ETH refutations remain unverified in the peer-reviewed literature.)

## Sources

- Karthik C. S. and Subhash Khot, "Almost Polynomial Factor Inapproximability for Parameterized k-Clique", [arXiv:2112.03983v3](https://arxiv.org/abs/2112.03983), Jan 2025, Section 7.
- Venkatesan Guruswami, Bingkai Lin, Xuandi Ren, Yican Sun, and Kewen Wu, "Almost Optimal Time Lower Bound for Approximating Parameterized Clique, Set Cover, and Dominating Set via Parameterized Additive Combinatorics", [arXiv:2404.08870v2](https://arxiv.org/abs/2404.08870), STOC 2025 / *J. ACM* 2025.
