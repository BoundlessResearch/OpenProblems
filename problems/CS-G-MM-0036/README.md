# Irrational-Volume Gabor Frame Property for Super-Gaussian Windows

## Question

For every fixed integer $k \ge 2$ and every pair $a, b > 0$ with irrational subcritical lattice volume $ab \in (0, 1) \setminus \mathbb{Q}$, is the super-Gaussian Gabor system $\mathcal{G}(g_{k}; a, b)$ always a frame for $L^{2}(\mathbb{R})$ (equivalently, is the bi-infinite Gramian $H(0)$ invertible on $\ell^{2}(\mathbb{Z})$), or does there exist an integer $k \ge 2$ and an irrational-volume pair $(a, b)$ with $ab \in (0, 1) \setminus \mathbb{Q}$ such that $(a, b) \notin \mathcal{F}(g_{k})$?

## Known

For a window $g \in L^{2}(\mathbb{R})$ and lattice parameters $a, b > 0$, the rectangular Gabor system is
$$\mathcal{G}(g; a, b) = \{M_{mb}T_{na}g : m, n \in \mathbb{Z}\}, \qquad (M_{\xi}T_{y}g)(x) = e^{2\pi i \xi x}g(x - y).$$
It is a **frame** for $L^{2}(\mathbb{R})$ if there exist constants $0 < A \le B < \infty$ such that $A\|f\|_{L^{2}(\mathbb{R})}^{2} \le \sum_{m, n \in \mathbb{Z}} |\langle f, M_{mb}T_{na}g\rangle|^{2} \le B\|f\|_{L^{2}(\mathbb{R})}^{2}$ for all $f \in L^{2}(\mathbb{R})$, and its **frame set** is $\mathcal{F}(g) = \{(a, b) \in (0, \infty)^{2} : \mathcal{G}(g; a, b) \text{ is a frame for } L^{2}(\mathbb{R})\}$. Consider the super-Gaussian (hyper-Gaussian) window family
$$g_{k}(x) = e^{-x^{2k}}, \qquad k = 2, 3, \dots,$$
which are even, strictly positive, strictly log-concave Schwartz windows whose Fourier transforms $\widehat{g_{k}}$ have infinitely many real sign changes (so $g_{k}$ is neither positive-definite nor totally positive; **Proposition 2.1**).

In `arXiv:2612.26496v1`, Lin, Wang, and Zhang show that unlike classical Gaussians ($k = 1$, where $\mathcal{F}(g_{1}) = \{ab < 1\}$) and totally positive windows, super-Gaussian windows do not have maximal frame sets:
- **Theorem 1.1 & Theorem 3.2**: For every integer $k \ge 2$, $\mathcal{F}(g_{k}) \subsetneq \{(a, b) \in (0, \infty)^{2} : ab < 1\}$. Specifically, on the redundancy-two hyperbola $ab = 1/2$, the Zak-transform slices $W_{0}(t)$ and $W_{1/4}(t)$ each have infinitely many sign-changing zeros tending to $0^{+}$, producing infinitely many non-frame scales $(t/2, 1/t) \notin \mathcal{F}(g_{k})$ accumulating at $t = 0$, whereas on every subcritical hyperbola $ab = \tau \in (0, 1)$, all sufficiently large scales $t > (\log 3 / ((1 - \tau/2)^{2k} - (\tau/2)^{2k}))^{1/(2k)}$ belong to $\mathcal{F}(g_{k})$.
- **Theorem 1.2 & Corollary 1.3**: Using discrete sine localization of the fiber Gramians $H(x)_{rs} = \sum_{n \in \mathbb{Z}} g_{k}(x + rL - na)g_{k}(x + sL - na)$ ($L = 1/b$), the authors prove an explicit $O((N+1)^{-2})$ finite-section error bound for the optimal lower frame bound $A_{*}$ and a closed-form three-exponential sufficient condition for $(a, b) \in \mathcal{F}(g_{k})$.

By **Remark 2.5**, whenever the lattice volume $ab \in (0, 1) \setminus \mathbb{Q}$ is irrational, $a\mathbb{Z} + L\mathbb{Z}$ is dense in $\mathbb{R}$ and the frame property $(a, b) \in \mathcal{F}(g_{k})$ reduces to the invertibility of the single bi-infinite Gramian $H(0)$ on $\ell^{2}(\mathbb{Z})$:
$$H(0)_{rs} = \sum_{n \in \mathbb{Z}} e^{-(r/b - na)^{2k} - (s/b - na)^{2k}}, \qquad r, s \in \mathbb{Z}.$$
While polynomial-Gaussian windows form frames at every irrational subcritical volume (Lemvig 2026) and rational-window counterexamples (Belov-Kulikov-Lyubarskii 2023) show that irrationality alone does not prevent frame failure when $\widehat{g}$ has real zeros, neither framework settles the super-Gaussian family $g_{k}$.

Primary source open-problem quote: > "For fixed $k \ge 2$, is $\mathcal{G}(g_{k};a,b)$ a frame for every pair $a,b>0$ with $ab\in(0,1)\setminus\mathbb{Q}$?"

## Sources

- [Super-Gaussian Gabor Frame Sets (arXiv:2612.26496)](https://arxiv.org/abs/2612.26496)
