# Is $\chi_{\mathrm{pcf}}^{h}(G)\le h\Delta+1$ for proper $h$-conflict-free colourings of graphs of sufficiently large maximum degree (Chuet–Dai–Ouyang–Pirot)?

## Question

A proper vertex colouring of a graph $G$ is $h$-conflict-free if every vertex $v$ has at least $\min\{h,\deg(v)\}$ colours appearing exactly once in its neighbourhood, and $\chi_{\mathrm{pcf}}^{h}(G)$ is the minimum number of colours in such a colouring. Is it true that for every integer $h\ge1$ there is a threshold $\Delta_0$ such that every graph $G$ of maximum degree $\Delta\ge\Delta_0$ satisfies $\chi_{\mathrm{pcf}}^{h}(G)\le h\Delta+1$?

## Known

Chuet, Dai, Ouyang and Pirot ("New bounds for proper $h$-conflict-free colourings", arXiv:2505.04543v2, Feb 2026; Random Structures & Algorithms 68(2): e70054, 2026, DOI 10.1002/rsa.70054) state it verbatim as Conjecture 7: "We conjecture that for every $h\ge 1$ and every graph $G$ of maximum degree $\Delta$ sufficiently large, the bound $\chi_{\mathrm{pcf}}^{h}(G) \le h\Delta + 1$ should hold, which would be tight." They prove $\chi_{\mathrm{pcf}}^{h}(G)\le h\Delta+O(h\log\Delta)$ (written $O(\log\Delta)$ for fixed $h$ in v1, improving Liu and Reed for $h=1$ and expanding work of Cho et al.), and, when the minimum degree satisfies $\delta\ge\max\{100h,2000\log\Delta\}$, the stronger $\chi_{\mathrm{pcf}}^{h}(G)\le\Delta+O(\sqrt{h\Delta})$. The conjectured $h\Delta+1$ is not reached. The case $h=1$ (every connected graph of maximum degree $\Delta\ge3$ has $\chi_{\mathrm{pcf}}(G)\le\Delta+1$, Caro, Petruševski and Škrekovski) is the related site entry CS-F-GRPH-0529; the present problem is the general-$h$ strengthening for large $\Delta$, which is distinct. arXiv and web searches in December 2026 found no proof or counterexample.

## Sources

- [New bounds for proper h-conflict-free colourings](https://arxiv.org/abs/2505.04543)
- [New bounds for proper h-conflict-free colourings (Random Structures & Algorithms 68(2), 2026)](https://doi.org/10.1002/rsa.70054)
