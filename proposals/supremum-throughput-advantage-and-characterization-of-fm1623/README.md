# Supremum Throughput Advantage and Characterization of Inter-Session Network Coding for One Unicast and One Multicast in Undirected Networks

## Question

For every integer $k \ge 2$, determine the exact supremum
$$\Lambda^{*}(k) := \sup_{G,\, c,\, \mathsf{S},\, \mathsf{T},\, \mathsf{M},\, |\mathcal{D}| = k} \lambda(G, \mathsf{S}, \mathsf{T}, \mathsf{M}, \mathcal{D})$$
of the inter-session over intra-session coding throughput advantage for one unicast and one $k$-receiver multicast in undirected networks. In particular, close the gap $162/161 \le \Lambda^{*}(2) \le 3/2$ for $k = 2$, determine whether $\lim_{k \to \infty} \Lambda^{*}(k) = 2$ or remains strictly below $2$, and find a general structural or algorithmic criterion deciding from $(G, c, \mathsf{S}, \mathsf{T}, \mathsf{M}, \mathcal{D})$ whether $\mathcal{C} \supsetneq \mathcal{C}_{\mathrm{intra}}$.

## Known

Let $G = (V, E)$ be a finite undirected graph with nonnegative edge capacities $c_{e} \ge 0$, hosting two independent communication sessions: a unicast session from source $\mathsf{S}$ to destination $\mathsf{T}$ ($\mathsf{S} \neq \mathsf{T}$) at rate $R_{1}$, and a multicast session from source $\mathsf{M}$ to a set of $k$ receivers $\mathcal{D}$ ($\mathsf{M} \notin \mathcal{D}$, $|\mathcal{D}| = k$) at rate $R_{2}$. Under a length-$T$ zero-error network code, each undirected edge $e$ carries at most $c_{e} T$ bits in both directions combined. Let $\mathcal{C} \subseteq \mathbb{R}_{\ge 0}^{2}$ denote the capacity region achievable by arbitrary (inter-session) network codes, and let $\mathcal{C}_{\mathrm{intra}} \subseteq \mathcal{C}$ denote the capacity region achievable by intra-session coding alone (where every bit transmission is pre-assigned to one session and may depend only on that session's message and prior symbols). The throughput advantage of inter-session coding over intra-session coding is
$$\lambda(G, \mathsf{S}, \mathsf{T}, \mathsf{M}, \mathcal{D}) := \inf\{\lambda \ge 1 : \mathcal{C} \subseteq \lambda\,\mathcal{C}_{\mathrm{intra}}\}.$$
While $\mathcal{C}_{\mathrm{intra}}$ is characterized exactly by a polynomial-size linear program (**Lemma 1**, Li et al. 2005, 2006), the general capacity region $\mathcal{C}$ with inter-session coding remains open.

Following the 2026 disproofs of the undirected multiple-unicast conjecture (Zhang, Li, and Li `arXiv:2610.09367`; Braverman and He `arXiv:2610.10108`; Zhang, Li, and Li `arXiv:2612.32008` for three unicasts), `arXiv:2612.49229v1` isolates inter-session coding in the minimal two-session setting of one unicast and one multicast:
- **Theorem 1 and Proposition 4**: Merging two of three unicasts into a single 3-receiver multicast transforms any three-unicast network with a coding advantage into a two-session undirected network with a strict inter-session advantage; applied to the 24-vertex core of `arXiv:2612.32008`, this yields a 28-vertex, 52-edge network with throughput advantage $98/97$.
- **Theorem 2 and Propositions 2-3**: Deleting one multicast receiver yields a 27-vertex, 50-edge simple undirected graph with integer capacities at most $4$ and only five distinct terminals, whose exact capacity regions are $\mathcal{C} = [0, 4] \times [0, 8]$ and $\mathcal{C}_{\mathrm{intra}} = \{(R_{1}, R_{2}) \in \mathcal{C} : 17 R_{1} + 32 R_{2} \le 322\}$, giving throughput advantage $162/161$.
- **Theorem 3**: For one unicast and one multicast with $k$ receivers, the throughput advantage is at most $2 - 1/k$ (tight at $1$ for $k = 1$ by Hu's theorem, and giving upper bound $3/2$ for $k = 2$).

Primary source open-problem quote: > "A second open problem is to determine the supremum of this advantage for a given number of multicast receivers."

## Sources

- [Inter-Session Coding in Undirected Networks: One Unicast, One Multicast (arXiv:2612.49229)](https://arxiv.org/abs/2612.49229)
