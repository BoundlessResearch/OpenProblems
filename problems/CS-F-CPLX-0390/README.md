# Is the $\Delta\approx q^{K/2}$ threshold for approximately counting proper $q$-colourings of $K$-uniform hypergraphs asymptotically tight?

## Question

Consider approximately counting the proper $q$-colourings of a $K$-uniform hypergraph of maximum vertex degree at most $\Delta$ (a colouring is proper when no hyperedge is monochromatic). Galanis, Guo and Wang proved that for every even $q\ge4$ this count is NP-hard to approximate once $\Delta\gtrsim q^{K/2}$, and conjectured that this hardness threshold is asymptotically tight (up to constant factors). Is the conjecture true — equivalently, for all sufficiently large $K$ and all $q\ge4$, is there a fully polynomial-time (randomised) approximation scheme for the number of proper $q$-colourings of $K$-uniform hypergraphs of maximum degree $\Delta$ whenever $\Delta\lesssim q^{K/2}$, so that the algorithmic and hardness exponents in $K$ coincide (up to constant factors)?

## Known

Galanis, Guo and Wang (arXiv:2107.05486, "Inapproximability of counting hypergraph colourings") prove: "We show in particular that for all even $q\geq 4$ it is NP-hard to approximate the number of colourings when $\Delta\gtrsim q^{K/2}$." This is their main contribution, which they describe as a "far more refined bound for the counting problem that goes well beyond the hardness of finding a colouring and which we conjecture that is asymptotically tight (up to constant factors)". On the algorithmic side, only a much weaker regime is covered: "An efficient algorithm exists if $\Delta\lesssim \frac{q^{K/3-1}}{4^KK^2}$ (Jain, Pham, and Vuong, 2021; He, Sun, and Wu, 2021)", so the algorithmic exponent ($\approx K/3$) and the hardness exponent ($\approx K/2$) do not match. The paper notes "there is no evidence of the right constant controlling the growth of the exponent in terms of $K$." Closing this gap — in particular providing an efficient approximate counting algorithm up to $\Delta\lesssim q^{K/2}$ — remains open as of December 2026; arXiv, the OpenAI mathematics release and the Valency list contain no resolution. This is the approximate-counting analogue of algorithmic phase-transition thresholds (cf. the Lovász Local Lemma regime for finding colourings).

## Sources

- [Inapproximability of counting hypergraph colourings](https://arxiv.org/abs/2107.05486)
