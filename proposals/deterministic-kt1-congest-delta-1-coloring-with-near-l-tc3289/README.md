# Deterministic KT1 CONGEST (Delta+1)-Coloring with Near-Linear Total Communication Bits in Polylogarithmic Rounds

## Question

Resolve the open problem **Deterministic KT1 CONGEST (Delta+1)-Coloring with Near-Linear Total Communication Bits in Polylogarithmic Rounds** in Distributed Graph Algorithms — Near-Linear-Communication (Delta+1)-Coloring. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch758D4D6.Domain6.TC3289_DetKT1CongestNearLinearBitsDeltaPlusOneColoring` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3289` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Magnus M. Halldorsson, Amirhossein Janfaza (2026-12-22), arXiv:2612.37184v1 [cs.DS], Fast Distributed (Delta+1)-Coloring with Near-Linear Total Communication (https://arxiv.org/abs/2612.37184) in Distributed Graph Algorithms — Near-Linear-Communication (Delta+1)-Coloring.

Background from the primary source abstract: Fast randomized algorithms for $(\Delta+1)$-coloring in the CONGEST model send messages over essentially every edge, so on a graph with $m$ edges their total communication is $\Omega(m)$, which can be $\Theta(n\Delta)$. We show that this is unnecessary. In the $KT_1$ variant of CONGEST with shared randomness, every $n$-vertex graph can be $(\Delta+1)$-colored with high probability using $\widetilde{O}(n)$ bits in total. The algorithm runs in $O(\log^* n)$ rounds when $\Delta\ge\log^{2+\delta}n$ for a constant $\delta>0$, and in $O(\log^3\log n)$ rounds otherwise, matching the algorithms of Halldorsson, Nolin, and Tonoyan, which communicate on all edges. This strengthens the answer, implicit in the distributed palette sparsification of Flin et al., to the coloring question of Pai, Pandurangan, Pemmaraju, and Robinson in the shared-randomness setting. Our contribution is the range $\Delta\ge C_\star\log^5 n$ for a sufficiently large constant $C_\star$, where the graph can have $\Theta(n^2)$ edges; for smaller $\Delta$ the graph has $\widetilde{O}(n)$ edges and existing algorithms already transmit $\widetilde{O}(n)$ bits. For large $\Delta$, we compute an almost-clique decomposition with $O(n\log n)$ messages, let each cluster leader learn its full membership list and install two-hop routes through distinct relays, and restrict every color trial to edges on which color lists sampled with shared randomness intersect. Unlike distributed palette sparsification, our algorithm also communicates outside the sparsified graph, while keeping the total communication near-linear.

Verbatim excerpt from the primary source abstract: "Unlike distributed palette sparsification, our algorithm also communicates outside the sparsified graph, while keeping the total communication near-linear."

## Sources

- [Fast Distributed $(\Delta+1)$-Coloring with Near-Linear Total Communication (arXiv:2612.37184)](https://arxiv.org/abs/2612.37184)
