# Can polynomial-time community detection attain the minimax rate $\exp(-C_{d,\varepsilon}/k)$ in the symmetric $k$-SBM whenever $\varepsilon^2 d\ge Kk^2$?

## Question

In the symmetric balanced $k$-SBM $\mathrm{SBM}_n(d,\varepsilon,k)$ the $n$ vertices are split into $k$ communities of size $n/k$ and distinct vertices are joined independently with probability $p_1=(1+(1-\tfrac1k)\varepsilon)\tfrac dn$ inside a community and $p_2=(1-\tfrac\varepsilon k)\tfrac dn$ across; let $C_{d,\varepsilon}=(\sqrt{np_1}-\sqrt{np_2})^2$. The minimax misclassification rate is $\exp(-(1+o(1))C_{d,\varepsilon}/k)$ (Zhang–Zhou). Is there a universal constant $K$ and a polynomial-time algorithm whose expected misclassification error (fraction of misclassified vertices, up to relabelling) is at most $\exp(-(1-o(1))C_{d,\varepsilon}/k)$ for every partition whenever $\varepsilon^2d\ge Kk^2$?

## Known

Ding, Hua, Lindberg, Steurer and Storozhenko ('Rate-optimal community detection near the KS threshold via node-robust algorithms', arXiv:2511.16613, COLT 2026) pose Question 1.1: "Can the minimax error rate exp(−C_{d,ε}/k) be achieved by efficient algorithms under the condition ε²d ⩾ Kk² for some universal constant K?" Their Theorem 1.3 (for $k\le n^{0.001}$, $d=o(n)$, even with $\eta\le1/\mathrm{poly}(k)$ node corruptions) achieves it under $\varepsilon^2d\ge Kk^2\log k$, and they write: "We leave as an open problem whether there exist polynomial-time algorithms that achieve the minimax error rate exp(−C_{d,ε}/k) under the weaker condition ε²d ⩾ Ω(k²). This problem remains open even in the non-robust setting." Earlier, Gao, Ma, Zhang and Zhou (2017) needed $\varepsilon^2d\ge\Omega(k^3)$, Zhang and Zhou's inefficient estimator works for $\varepsilon^2d\ge\Omega(k\log k)$, and weak recovery is possible in polynomial time exactly above the Kesten–Stigum threshold $\varepsilon^2d>k^2$. For a fixed number of communities, spectrally initialised variational EM is first-order optimal (arXiv:2610.04376), which does not address the dependence on $k$. Related entries: private exact recovery in the SBM (CS-C-PRIV-0068), CS-H-RS-0027, CS-H-RS-0030. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Rate-optimal community detection near the KS threshold via node-robust algorithms](https://arxiv.org/abs/2511.16613)
