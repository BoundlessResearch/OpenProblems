# Membership of Unbounded-Cost Second-Stage Recoverable Assignment in RNC

## Question

Given a complete bipartite graph $K_{n,n}$, a frozen first-stage perfect matching $M_1$, an unbounded integer second-stage edge cost function $c_2 : E(K_{n,n}) \to \mathbb{Z}$, a commonality threshold $k \in \mathbb{N}$, and a target cost bound $Z \in \mathbb{Z}$, is deciding whether there exists a second-stage perfect matching $M_2$ satisfying $|M_1 \cap M_2| \ge k$ and $c_2(M_2) \le Z$ (the second-stage recoverable assignment problem `2S-RecovAP`) contained in the randomized parallel complexity class $\mathsf{RNC}$?

## Known

From the source abstract (arXiv:2010.11456):

> "First, we show that the problem is W[1]-hard with respect to the parameter $k$, and also with respect to the recoverability parameter $k&#39;=n-k$."


- Fischer, Hartmann, Lendl, and Woeginger (`arXiv:2010.11456v1`, Section 1 and Section 5) showed that when all second-stage costs $c_2$ are polynomially bounded in $n$, `2S-RecovAP` lies in $\mathsf{RNC}_2$ (building on Şeref et al. and the Mulmuley–Vazirani–Vazirani 1987 isolating-lemma reduction), and proved conversely that `Exact Matching in Red-Blue Bipartite Graphs` reduces in logspace (hence in $\mathsf{NC}_2$) to `2S-RecovAP` even with $\{0,1\}$ costs.
- When $c_2$ is given in binary and not polynomially bounded, `arXiv:2010.11456v1` (Section 5) notes that `2S-RecovAP` remains open: placing it in $\mathsf{RNC}$ would in particular place minimum-cost perfect matching in bipartite graphs (without unary weight bounds) in $\mathsf{RNC}$, a famous problem open since Mulmuley–Vazirani–Vazirani (1987).
- Recent deterministic sequential progress on unweighted bipartite exact matching (`arXiv:2604.01571v4`, April 2026, claiming an $O(n^6)$ $\mathsf{P}$ algorithm conditional on eight formalized hypotheses in Lean 4) addresses neither parallel complexity ($\mathsf{NC}/\mathsf{RNC}$) nor super-polynomially bounded edge costs $c_2$, leaving $\mathsf{RNC}$ membership of unbounded-cost `2S-RecovAP` open.

## Sources

- Dennis Fischer, Tim A. Hartmann, Stefan Lendl, and Gerhard J. Woeginger (2020), *An Investigation of the Recoverable Robust Assignment Problem* ([arXiv:2010.11456v1](https://arxiv.org/abs/2010.11456)), Section 1 and Section 5.
- Yuefeng Du (2026), *Bipartite Exact Matching in P* ([arXiv:2604.01571v4](https://arxiv.org/abs/2604.01571)).
