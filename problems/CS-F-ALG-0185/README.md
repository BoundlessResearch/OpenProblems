# Tight Cutwidth-Parameterized Complexity of List H-Homomorphism

## Question

What is the tight base of the exponential running time for the **List $H$-Homomorphism** problem parameterized by the cutwidth $k$ of the host graph $G$, closing the gap left by Groenland et al. (ICALP 2024) between $(\mathrm{mimsup}(H) - o(1))^k \cdot n^{O(1)}$ lower bounds (under SETH) and $\exp(O(\mathrm{mimsup}(H)\, k \log k)) \cdot n^{O(1)}$ upper bounds (and determining whether small representative sets can also be computed efficiently)?

## Known

- Groenland, Mannens, Nederlof, Piecyk, and Rzążewski (ICALP 2024, `arXiv:2312.03859`) introduced the asymptotic rank parameter $\mathrm{mimsup}(H)$ and showed that List $H$-Homomorphism cannot be solved in time $(\mathrm{mimsup}(H) - \varepsilon)^k \cdot n^{O(1)}$ under SETH, while proving existence of small representative sets yielding an $\exp(O(\mathrm{mimsup}(H)\, k \log k)) \cdot n^{O(1)}$ upper bound when computed explicitly.
- Bojikian, Chekan, and Kratsch (2025) resolve tight cutwidth-parameterized bounds for several other classical problems (such as Independent Set variants and Coloring/Dominating problems), while explicitly highlighting in Section 7 Open Question (iii) that closing the $\mathrm{mimsup}(H)^k$ versus $\exp(O(\mathrm{mimsup}(H)\, k \log k))$ cutwidth gap for List $H$-Homomorphism remains open.

In the primary source ([arXiv:2502.15884](https://arxiv.org/abs/2502.15884)), the authors state verbatim: "The SETH-tight parameterized complexity of problems on graphs of bounded pathwidth (and treewidth) has been actively studied over the past decade while for cutwidth the complexity of many classical problems remained open."

## Sources

- Narek Bojikian, Vera Chekan, and Stefan Kratsch (2025), *Tight Bounds for some Classical Problems Parameterized by Cutwidth* ([arXiv:2502.15884v1](https://arxiv.org/abs/2502.15884)), Section 1 and Section 7, Open Question (iii).
- Carla Groenland, Isja Mannens, Jesper Nederlof, Marta Piecyk, and Paweł Rzążewski (2024), *Towards Tight Bounds for the Graph Homomorphism Problem Parameterized by Cutwidth via Asymptotic Rank Parameters* (ICALP 2024, [arXiv:2312.03859v1](https://arxiv.org/abs/2312.03859)).
