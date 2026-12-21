# Is $(3-\sqrt5)/2$ the optimal selectability of online contention resolution schemes for bipartite matchings?

## Question

Let $G$ be a bipartite graph and $x$ a point of its matching polytope; each edge $e$ is active independently with probability $x_e$. Edges arrive one by one in an order fixed by an adversary, and an online contention resolution scheme (OCRS) must irrevocably decide whether to select each active edge, keeping the selected edges a matching. It is $\alpha$-selectable if every edge is selected with probability at least $\alpha x_e$. Is it true that for every $\alpha>(3-\sqrt5)/2$ there are $G$ and $x$ for which no OCRS is $\alpha$-selectable?

## Known

Aminian, Niazadeh and Nuti ("Stationary Online Contention Resolution Schemes: Theory and Applications to Bayesian Online Resource Allocation", arXiv:2603.21532v3, Sections 1.2 and 5.2) obtain the factor $(3-\sqrt5)/2$ for bipartite matchings: "The factor is also optimal for a natural class of OCRSs (satisfying a concentration property), and is conjectured to be optimal in general." The conjecture is due to Ma, MacRury and Nuti ("Online Matching and Contention Resolution for Edge Arrivals with Vanishing Probabilities", arXiv:2406.14506), who show that no OCRS for bipartite matchings is better than $0.390$-selectable; the known gap is $[0.382,0.390]$. arXiv and web searches in December 2026 found no resolution.

## Sources

- [Stationary Online Contention Resolution Schemes: Theory and Applications to Bayesian Online Resource Allocation](https://arxiv.org/abs/2603.21532)
- [Online Matching and Contention Resolution for Edge Arrivals with Vanishing Probabilities](https://arxiv.org/abs/2406.14506)
