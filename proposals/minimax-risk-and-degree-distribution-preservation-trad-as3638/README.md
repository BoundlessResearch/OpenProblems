# Minimax Risk and Degree-Distribution Preservation Trade-Offs for Edge-Local Differentially Private Graph Neural Network Classification

## Question

Consider graph-level classification on unattributed $n$-vertex graphs $G = (V, E)$ drawn from a class of sparse random graph distributions $\mathcal{P}$ (such as multi-class stochastic block models or degree-corrected graphon families with maximum expected degree $\Delta = o(n)$) where each user $i \in V$ holds their adjacency list $a_i \in \{0, 1\}^n$ and applies an $\varepsilon$-edge local differentially private ($\varepsilon$-edge-LDP) local randomizer $R_i$ before sending a privatized graph $\tilde{G}$ to an untrusted server training a message-passing Graph Neural Network (GNN). Hidano and Murakami (arXiv:2202.10209v6) introduce Degree-Preserving Randomized Response (DPRR), splitting the privacy budget $\varepsilon = \varepsilon_1 + \varepsilon_2$ between Laplace degree estimation and Warner randomized response with degree-preserving edge sampling, demonstrating strong empirical GNN classification accuracy at $\varepsilon = 1$. Establish tight non-asymptotic minimax excess-risk lower and upper bounds for unattributed graph classification under $\varepsilon$-edge-LDP as a joint function of $(n, \Delta, \varepsilon)$ and the graph-family separation margin, and determine the information-theoretically optimal budget allocation $(\varepsilon_1^*, \varepsilon_2^*)$ between degree-sequence estimation and randomized-response edge perturbation (as well as whether non-interactive degree-preserving mechanisms match interactive $\varepsilon$-edge-LDP protocols up to constant factors).

## Known

Local differential privacy on graph topologies is critical for privacy-preserving social, epidemiological, and molecular network learning without a trusted curator. While Hidano and Murakami (arXiv:2202.10209v6) show empirically that preserving node degrees dramatically improves GNN accuracy under edge-LDP, sharp minimax classification risk and optimal budget-splitting theory remain open.

## Sources

- [Degree-Preserving Randomized Response for Graph Neural Networks under Local Differential Privacy (arXiv:2202.10209)](https://arxiv.org/abs/2202.10209)
