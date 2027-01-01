# Optimal Polylogarithmic Depth and Work-Optimal CREW/EREW PRAM Bounds for Exact Negative-Weight All-Pairs Shortest Paths

## Question

Let $G = (V, E, w)$ be a directed graph with $|V| = n \ge 2$, $|E| = m \ge 1$, and real edge-weight function $w : E \to \mathbb{R}$ (allowing negative weights). A parallel APSP algorithm must either certify the existence of a negative-weight directed cycle or return the exact distance matrix $d : V \times V \to \mathbb{R} \cup \{+\infty\}$ and a valid shortest-path tree rooted at every $s \in V$.

**Open Problem (Two-Part PRAM Tightness Characterization).**
1. **Work-Optimal / Optimal-Depth CREW PRAM Frontier:** Does there exist a deterministic CREW PRAM algorithm solving exact real-weighted (possibly negative) APSP in $O(nm)$ work (matching the Karger-Koller-Phillips $\Omega(nm)$ path-comparison lower bound without polylogarithmic loss) and $O(\log^2 n)$ depth (or $O(\log n)$ depth)? Conversely, prove an $\Omega(\log^2 n)$ depth lower bound for any deterministic CREW PRAM algorithm restricted to $\tilde{O}(nm)$ work in the path-comparison model.
2. **EREW PRAM Exclusive-Read Barrier:** Does there exist a deterministic EREW PRAM algorithm (forbidding concurrent reads of shared distance/walk entries) that solves exact real-weighted APSP with negative edges in $O(nm \,\mathrm{polylog}(n))$ work and $O(\mathrm{polylog}(n))$ depth, or does eliminating concurrent reads impose a polynomial work penalty $\Omega(n^{2+\varepsilon})$ or super-polylogarithmic depth lower bound?

## Known

Computing exact All-Pairs Shortest Paths (APSP) in directed graphs with real (possibly negative) edge weights is a foundational problem in parallel computing. Answering a long-standing question of Ullman and Yannakakis (1991) and Manoharan and Ramachandran (2025), Lifshitz (2026) presents a deterministic CREW PRAM algorithm that detects negative cycles and otherwise outputs all pairwise distances and a shortest-path tree per source in $O(nm \log^3 n)$ work and $O(\log^3 n)$ depth on graphs with $n$ vertices and $m$ edges. In the path-comparison model on directed graphs, Karger, Koller, and Phillips (1993) proved an $\Omega(nm)$ work lower bound for constructing shortest-path trees, meaning Lifshitz's work bound is optimal up to a $\log^3 n$ factor.

Two fundamental parallel-complexity questions remain open beyond Lifshitz (2026): (1) tightening the polylogarithmic depth and work factors on CREW PRAM (down to $O(nm)$ or $O(nm \log n)$ work and $O(\log^2 n)$ or $O(\log n)$ depth), and (2) determining whether $\tilde{O}(nm)$ work and $\mathrm{polylog}(n)$ depth for exact negative-weight APSP is achievable on the strictly weaker **EREW PRAM** (exclusive-read exclusive-write) without concurrent memory reads.

- **Beyond Background Paper:** Lifshitz (2026) achieves $O(nm \log^3 n)$ work and $O(\log^3 n)$ depth specifically on a CREW PRAM using concurrent reads of intermediate distance tables; neither eliminating the $\log^3 n$ work overhead, reducing depth below $O(\log^3 n)$, nor porting to EREW PRAM is resolved.
- **Degenerate Guards:** Require $n \ge 2$, $m \ge 1$, finite real weights $w(e) \in \mathbb{R}$, and explicit separation between graphs containing a negative-weight cycle and graphs where all shortest-path distances are finite or $+\infty$.

## Sources

- [Parallel Exact All-Pairs Shortest Paths (arXiv:2612.47483)](https://arxiv.org/abs/2612.47483)
