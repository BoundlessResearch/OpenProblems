# Is the localization capture time of every connected graph linear in its order?

## Question

In the localization game on a finite connected graph $G$ on $n$ vertices, an invisible robber occupies a vertex and may move to a neighbour each round; the cops choose a set of at most $k$ probe vertices and learn the graph distance from the robber to each probe. The localization number $\zeta(G)$ is the least $k$ for which the cops can guarantee pinning the robber to a single vertex, and the localization capture time $\mathrm{capt}_\zeta(G)$ is the least number of rounds needed by $\zeta(G)$ probes under optimal play. Is there an absolute constant $C$ such that $\mathrm{capt}_\zeta(G)\le C\cdot n$ for every connected graph $G$ on $n$ vertices?

## Known

Behague, Bonato, Huggan, Marbach and Pittman (The localization capture time of a graph, arXiv:2105.09806, 2021) introduce the parameter and write in the abstract: "We conjecture that the capture time is linear in the order of the graph, and show that the conjecture holds for graph families such as trees and interval graphs." The conjecture is thus established only for restricted classes. Iršič Chenoweth and Skrt (Localization game capture time of trees and outerplanar graphs, arXiv:2508.10443, 2025, revised 2026) improve the upper bound for trees and prove the conjecture for a subclass of outerplanar graphs, and state that proving it in general appears very difficult; no general proof is known. This localization game, in which the robber is invisible and located by distance probes, is distinct from the classical cops-and-robbers game; the capture-time question for that game appears separately (CS-F-GRPH-0140, tightness of the 3-cop capture time bound for planar graphs). arXiv and web searches in December 2026 found no resolution.

## Sources

- [The localization capture time of a graph](https://arxiv.org/abs/2105.09806)
- [Localization game capture time of trees and outerplanar graphs](https://arxiv.org/abs/2508.10443)
