# Is there a polynomial-time constant-factor approximation for minimum-cost $k$-node-connected spanning subgraph over the full range of $k$?

## Question

In the Minimum-Cost $k$-Node-Connected Spanning Subgraph problem ($k$-CS), the input is a graph $G$ on $n$ vertices with non-negative integer edge costs and an integer $k$ with $1\le k<n$; a feasible solution is a spanning subgraph $H$ of $G$ that is $k$-node-connected (it stays connected after deleting any set of fewer than $k$ vertices), and the objective is to minimise the total cost of $H$. Is there a deterministic polynomial-time algorithm that, for some fixed constant $\alpha\ge1$ independent of $k$ and $n$, always outputs a $k$-node-connected spanning subgraph of cost at most $\alpha\cdot\mathrm{OPT}$, over the full parameter range $1\le k<n$?

## Known

Amir Belgi and Zeev Nutov ("Constant-factor approximation algorithms for minimum-cost k-node-connectivity augmentation", arXiv:2611.35858, November 2026) give constant-factor approximations for the one-step $k$-node-connectivity augmentation problem ($13/4$ for directed and $17/3$ for undirected graphs), settling that case for all $n$ and $k$ and improving the previous best $O(\min\{\log(n-k),\log(n/(n-k))\})$. Their "Further directions" section states verbatim: "A constant approximation for k-CS over the full parameter range also remains open." The best general constant-factor result for $k$-CS, the Cheriyan--Vegh $6$-approximation, requires $n\ge k^3(k-1)+k$; Nutov later improved the size requirement to $n=\Omega(k^3)$, but over the full range $1\le k<n$ only polylogarithmic ratios (Kortsarz--Nutov, and $O(\log k\,\log(n/(n-k)))$) are known. The search for a constant-factor approximation for minimum-cost $k$-connected spanning subgraphs has been open for three decades. Distinct from the edge/arc-connectivity site entries CS-F-OPT-0005 (6/5 conjecture for 2-edge-connected spanning subgraphs), CS-F-OPT-0053 (weighted 2-edge-connected spanning subgraph). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Constant-factor approximation algorithms for minimum-cost k-node-connectivity augmentation](https://arxiv.org/abs/2611.35858)
