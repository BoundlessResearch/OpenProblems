# Does every filtration of flag complexes on $n$ vertices have at most $\beta_k(X(\mathcal T_{n,k+1}))$ intervals in its degree-$k$ barcode (Beers–Botnan conjecture)?

## Question

For a graph $G$ let $X(G)$ be its flag (clique) complex, and let $\mathcal T_{n,r}$ be the Turán graph on $n$ vertices with $r$ balanced parts. Let $\mathcal G=(G_1\subseteq G_2\subseteq\cdots\subseteq G_m)$ be a filtration of graphs on $n$ vertices, and let $\mathcal B_k(\mathcal G)$ be the barcode of the persistence module $H_k(X(G_1))\to\cdots\to H_k(X(G_m))$ over a field. Is it true that for every $k\ge1$ and every such filtration $|\mathcal B_k(\mathcal G)|\le\beta_k(X(\mathcal T_{n,k+1}))$?

## Known

Beers and Botnan ("Extremal Betti Numbers and Persistence in Flag Complexes", arXiv:2502.21294v1, SoCG 2025) prove that $\beta_k(X(G))$ is maximised over graphs on $n$ vertices by $G=\mathcal T_{n,k+1}$. They build an edgewise filtration ending at $\mathcal T_{n,k+1}$ that achieves the maximal number of intervals and maximal total persistence among edgewise filtrations with $|E(\mathcal T_{n,k+1})|$ edges. They prove the bound $|\mathcal B_1(\mathcal G)|\le\beta_1(X(\mathcal T_{n,2}))$ for every filtration of $K_n$, with equality characterised. Section 8 states the general bound as Conjecture 1. The case $k=1$ is therefore settled, and the conjecture is open for $k\ge2$. The statement is single-paper. arXiv searches in December 2026 found nothing that settles it. The searches covered titles containing "flag complexes" and "Betti", author Botnan with abstract "barcode", and titles containing "barcode" with abstract "flag complex". Two web searches found nothing either. Related site entries on persistence are different questions: CS-F-CG-0082 (the Botnan–Lesnick convex-interval conjecture), CS-F-CG-0090 (stability constants), CS-F-CG-0096 (universality of the interleaving distance) and CS-F-CG-0092 (Vietoris–Rips complexes of torus grids).

## Sources

- [Extremal Betti Numbers and Persistence in Flag Complexes](https://arxiv.org/abs/2502.21294)
