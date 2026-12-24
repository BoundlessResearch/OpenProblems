# Does annealed Glauber dynamics sample the spiked-Wigner posterior in polynomial time for some temperatures beyond $\beta=\lambda$?

## Question

Let $x$ be uniform on $\{\pm1\}^N$ and observe $M=W+\frac{\lambda}{N}xx^{\top}$, where $W\sim\mathrm{GOE}(N)$ has $W_{ij}=W_{ji}\sim\mathcal N(0,1/N)$ for $i\ne j$ and $W_{ii}\sim\mathcal N(0,2/N)$. For $\beta>0$ let $\mu_{\beta M}(\sigma)\propto\exp(\frac{\beta}{2}\sigma^{\top}M\sigma)$ on $\{\pm1\}^N$. Fix $\lambda>1$. Is there a threshold $\beta_\lambda>\lambda$ such that for every $\beta<\beta_\lambda$, heat-bath Glauber dynamics run along a suitable increasing schedule of inverse temperatures ending at $\beta$ (annealing) outputs, with high probability over $(x,W)$, a sample within small total-variation distance of $\mu_{\beta M}$ after $\mathrm{poly}(N)$ (or even $O(N\log N)$) steps? The paper conjectures this with the specific threshold $\beta_\lambda$ = the largest $\beta$ at which its state-evolution recursion has a nonzero fixed point $z$ with $(\beta,\beta\lambda z)$ above the AT line $\beta^2\mathbb E[\mathrm{sech}^4(\beta g\sqrt q+\beta\lambda z)]<1$.

## Known

Stated as Conjecture 3.5 by Rajaraman and Wu ("Markov Chains Approximate Message Passing", arXiv:2512.02384v3, Section 3). They analyse a one-dimensional "restricted Gaussian dynamics" (RGD) chain that simulates approximate message passing and show that, from a warm start, it reaches the Bayes-optimal correlation; their transfer of these guarantees to Glauber dynamics is conditional on fast-mixing conjectures for the Sherrington–Kirkpatrick model with external field, so even the range $\beta\le\lambda$ (which includes the true posterior $\beta=\lambda$) is not known unconditionally. Their Remark 1.11 notes that simulations suggest the correlation with the spike keeps increasing past $\beta=\lambda$. A related annealing question for Ising tensor PCA is MATH-AN-PR-0047. This is a single-paper conjecture; arXiv and web searches in December 2026 found no resolution.

## Sources

- [Markov Chains Approximate Message Passing](https://arxiv.org/abs/2512.02384)
