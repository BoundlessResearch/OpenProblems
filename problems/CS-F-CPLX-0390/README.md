# Is the $\Delta\approx q^{K/2}$ threshold for approximately counting proper $q$-colourings of $K$-uniform hypergraphs asymptotically tight?

## Question

Consider approximately counting the proper $q$-colourings of a $K$-uniform hypergraph of maximum vertex degree at most $\Delta$ (a colouring is proper when no hyperedge is monochromatic). Galanis, Guo and Wang proved that for every even $q\ge4$ this count is NP-hard to approximate once $\Delta\gtrsim q^{K/2}$, and conjectured that this hardness threshold is asymptotically tight (up to constant factors). Is the conjecture true — equivalently, for all sufficiently large $K$ and all $q\ge4$, is there a fully polynomial-time (randomised) approximation scheme for the number of proper $q$-colourings of $K$-uniform hypergraphs of maximum degree $\Delta$ whenever $\Delta\lesssim q^{K/2}$, so that the algorithmic and hardness exponents in $K$ coincide (up to constant factors)?

## Known

Galanis, Guo and Wang ("Inapproximability of counting hypergraph colourings", arXiv:2107.05486; ACM Transactions on Computation Theory, Dec 2022) prove: "We show in particular that for all even $q\geq 4$ it is NP-hard to approximate the number of colourings when $\Delta\gtrsim q^{K/2}$." This is their main contribution, which they conjecture is asymptotically tight in the $K/2$ exponent (up to constant factors in $\log_q \Delta$ / leading constants). On the algorithmic side for general $K$-uniform hypergraphs, the known regime remains around $\Delta\lesssim q^{K/3}$ (e.g., $\Delta\lesssim \frac{q^{K/3-1}}{4^K K^2}$; Jain, Pham, and Vuong, 2021; He, Sun, and Wu, 2021), while for linear hypergraphs stronger bounds hold ($\Delta\lesssim q^{K/2-o(K)}$; Feng, Guo, and Wang, APPROX/RANDOM 2022, arXiv:2202.05554). Note that proved hardness covers even $q\ge 4$, whereas the algorithmic question asks about all $q\ge 4$. Closing the gap between $\Delta\lesssim q^{K/3}$ and $\Delta\gtrsim q^{K/2}$ for general $K$-uniform hypergraphs remains open as of December 2026; arXiv and web searches found no resolution.

## Sources

- [Inapproximability of counting hypergraph colourings (arXiv / ACM TOCT, Dec 2022)](https://arxiv.org/abs/2107.05486)
- [Sampling proper colorings of linear hypergraphs (Feng, Guo, Wang, 2022)](https://arxiv.org/abs/2202.05554)
