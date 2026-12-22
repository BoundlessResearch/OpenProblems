# The Devillers–Duchon–Glisse–Goaoc concentration conjecture: does the order-type distribution of random point sets concentrate on a vanishing fraction of order types?

## Question

The order type of $n$ points in general position in the plane is the combinatorial data recording, for every ordered triple, whether it turns clockwise or counter-clockwise. For each $n$ let $\mu_n$ be the probability distribution on order types of size $n$ obtained by sampling $n$ independent points uniformly from the unit square, and let $N_n$ be the number of (realizable) order types of $n$ points. Devillers, Duchon, Glisse and Goaoc conjecture that the sequence $(\mu_n)$ is concentrated: there is a sequence of sets $S_n$ of order types with $\lvert S_n\rvert/N_n\to 0$ while $\mu_n(S_n)\to 1$; equivalently $\mu_n$ and the uniform counting measure on order types are asymptotically singular, so uniform random sampling explores only a vanishing fraction of all order types. Does this concentration hold?

## Known

Devillers, Duchon, Glisse and Goaoc (On Order Types of Random Point Sets, arXiv:1812.08525, 2018; v3 2020) pose this as Conjecture 3; the abstract states it informally ("we conjecture that many probability distributions on order types defined in this way are heavily concentrated and therefore sample inefficiently the space of order types"), while Section 1.2 gives the crisp measure-theoretic form above. (The batch header framed the conjecture as an entropy gap; the paper itself uses the asymptotic-singularity formulation, which is what is recorded here.) The authors prove the conjecture cannot be established by an efficient-encoding argument: determining the chirotope of a uniform sample takes $4n\log_2 n+O(n)$ bits on average, matching the number of chirotopes $n^{4n+\Theta(n/\log n)}$, whereas the number of order types grows at least like $n^{3n+o(n)}$. They give experimental evidence for $n=10,11$ (a few percent of order types carry $90\%$ of the mass at $n=10$). Goaoc and Welzl (Convex Hulls of Random Order Types, SoCG 2020, arXiv:2003.08456) prove a concentration statement for samples from convex planar domains and from Gaussians, a related result that does not settle the square case. arXiv and web searches in December 2026 found no resolution; the problem is on neither the OpenAI mathematics list nor the Valency list.

## Sources

- [On Order Types of Random Point Sets](https://arxiv.org/abs/1812.08525)
- [Convex Hulls of Random Order Types](https://arxiv.org/abs/2003.08456)
