# Hua–Mok universal murmuration conjecture: do root-number-weighted prime and prime-power averages sample the same leading murmuration profile at $p^k/X$?

## Question

Let $\mathcal{F}$ be a self-dual family of primitive $\mathrm{GL}_2$ automorphic forms (without selection on Fourier coefficients or root signs), where each $f \in \mathcal{F}$ has root number $\varepsilon(f) \in \{-1, 1\}$ and analytic conductor $C(f)$. For $X < Y$, let $\mathcal{F}_{X,Y} = \{f \in \mathcal{F} : X < C(f) \le Y\}$ be the conductor window, and for a prime $p$ and integer $k \ge 1$, let $\lambda_{f,k}(p)$ denote the unitary-normalized $p^k$-th Hecke eigenvalue (including at ramified primes as specified in Hua–Mok, Conjecture 1.1).

Suppose that the prime murmuration ($k = 1$) exists with a continuous profile function $G_{\mathcal{F}} : (0, \infty) \to \mathbb{R}$ at the $\sqrt{X}$ scale: for every compact subset $K \Subset (0, \infty)$ and suitable windows $(X, Y)$,
$$\frac{1}{|\mathcal{F}_{X,Y}|} \sum_{f \in \mathcal{F}_{X,Y}} \varepsilon(f)\,\lambda_{f,1}(p) = \frac{G_{\mathcal{F}}(p/X)}{\sqrt{X}} + o_{\mathcal{F}, K}(X^{-1/2}) \quad (p/X \in K).$$
Conjecture 1.1 of Hua and Mok (arXiv:2609.00777, p. 2) asserts that for every **fixed** integer $k \ge 2$ and every compact $K \Subset (0, \infty)$, the root-number-weighted prime-power averages sample the same continuous leading profile $G_{\mathcal{F}}$ at the effective position $p^k / X$, locally uniformly on $K$:
$$\frac{1}{|\mathcal{F}_{X,Y}|} \sum_{f \in \mathcal{F}_{X,Y}} \varepsilon(f)\,\lambda_{f,k}(p) = \frac{G_{\mathcal{F}}(p^k / X)}{\sqrt{X}} + o_{\mathcal{F}, k, K}(X^{-1/2}) \quad (p^k / X \in K).$$
Does this universal prime-power murmuration conjecture hold for general self-dual $\mathrm{GL}_2$ families $\mathcal{F}$?

## Known

Posed by Shenghao Hua and Chung Pang Mok ("Universal murmuration and Hecke augmentation", arXiv:2609.00777, September 2026, Conjecture 1.1, p. 2), with the verbatim abstract statement: *"We conjecture that root number weighted averages of unitary normalized coefficients at primes and prime powers sample the same leading profile when placed at the effective position $p^k/X$, where $X$ is the conductor scale."* In Remark 1.3, they also note the prime-power range constraint $r \le 2\sqrt{y}$ in their analysis.

Murmurations were discovered by He, Lee, Oliver, and Pozdnyakov and first proved for $k=1$ by Zubrilina; the prime-power case was studied by Debanjana Kundu and Katharina Mueller ("Murmurations of Modular Forms and $p$-power Coefficients", arXiv:2507.00738, accepted in *Mathematical Proceedings of the Cambridge Philosophical Society*), and related murmuration developments include Nelson, Ross, Wassercug, and Xue (arXiv:2609.29631, 28 August 2026). Hua and Mok prove Conjecture 1.1 for weight-2 newforms of squarefree level in the level aspect (with rational Fourier coefficients corresponding to elliptic curves) for each fixed $k$, under short-window and growth hypotheses, and give numerical evidence on elliptic-curve isogeny-class representatives. The general Conjecture 1.1 across arbitrary self-dual $\mathrm{GL}_2$ families (for each fixed $k \ge 2$) remains open as of December 2026.

## Sources

- [Universal murmuration and Hecke augmentation (arXiv:2609.00777)](https://arxiv.org/abs/2609.00777)
- [Kundu & Mueller, Murmurations of Modular Forms and $p$-power Coefficients (arXiv:2507.00738)](https://arxiv.org/abs/2507.00738)
- [Nelson, Ross, Wassercug & Xue (arXiv:2609.29631)](https://arxiv.org/abs/2609.29631)
