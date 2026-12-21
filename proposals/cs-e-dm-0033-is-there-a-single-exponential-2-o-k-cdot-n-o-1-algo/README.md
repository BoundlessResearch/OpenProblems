# Is there a single-exponential $2^{O(k)}\cdot n^{O(1)}$ algorithm for uniform cluster vertex splitting (UCEVS and UCIVS)?

## Question

A uniform cluster graph is a $P_3$-free graph in which every clique (connected component) has the same size. In Uniform Cluster Inclusive Vertex Splitting (UCIVS, resp. Exclusive, UCEVS), a vertex may be replaced by two copies whose neighbourhoods union to (resp. partition) its neighbourhood; given a graph $G$ and parameter $k$, decide whether at most $k$ such splits turn $G$ into a uniform cluster graph. Is there an algorithm running in time $2^{O(k)}\cdot n^{O(1)}$ for both UCEVS and UCIVS?

## Known

Ajinkya Gaikwad, Hitendra Kumar and Soumen Maity, "Parameterized Algorithms for Editing to Uniform Cluster Graph" (arXiv:2404.10023v3, February 2025), give $k^{O(k)}\cdot n^{O(1)}=2^{O(k\log k)}\cdot n^{O(1)}$ FPT algorithms for UCEVS and UCIVS (building on Misra, Mittal, Saurabh and Thakkar, ISAAC 2023) and ask in Section 6 whether a single-exponential $2^{O(k)}\cdot n^{O(1)}$ algorithm exists. No resolution was found. This is distinct from CS-E-DM-0027 (bicluster editing with vertex splitting kernel) and CS-E-DM-0004 (cluster LP integrality gap for correlation clustering). The OpenAI release and the Valency list do not claim it.

## Sources

- [Parameterized Algorithms for Editing to Uniform Cluster Graph](https://arxiv.org/abs/2404.10023)
