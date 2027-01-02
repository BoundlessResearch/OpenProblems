# Optimal Square-Root Sublinear-Time Community Membership Oracle Under Arbitrary Noise

## Question

Resolve the open problem **Optimal Square-Root Sublinear-Time Community Membership Oracle Under Arbitrary Noise** in Sublinear Algorithms and Spectral Graph Theory — Robust Clustering Oracles. Specifically, prove or disprove the formal proposition `CuratedFormal10Batch753D4D6.Domain6.TC3270_OptimalSqrtSublinearRobustClustering` specified in the accompanying standalone Lean 4 file `formal.lean` (which defines all underlying discrete models, complexity or correctness predicates, and verified sanity check `sanity_TC3270` in Core Lean 4 with zero third-party dependencies).

## Known

This frontier open problem arises from Michael Kapralov, Ekaterina Kochetkova (2026-12-22), arXiv:2612.37239v1 [cs.DS], Sublinear Time Clustering: Taming Random Walks in Arbitrary Noise (https://arxiv.org/abs/2612.37239) in Sublinear Algorithms and Spectral Graph Theory — Robust Clustering Oracles.

Background from the primary source abstract: Given two vertices $u, v$ in a graph $G$, can one quickly tell if both belong to a community $S$ or exactly one does? A community $S$ is a vertex-induced expander separated by an $\epsilon$-sparse cut from $V\setminus S$. A classical birthday-paradox argument, following Goldreich and Ron'1997, shows that at least $\Omega(\sqrt{|S|})$ queries to the graph $G$ are needed, but is there an algorithm that matches this bound? One might hope that collision statistics of $\approx \sqrt{|S|}$ random walks of logarithmic length from $u$ and $v$ would suffice. But these statistics are heavily polluted by noise from $V\setminus S$, due to the unstable $\ell_2$ nature of collision counting. For small $\epsilon\in (0, 1)$, we give an algorithm that distinguishes the two cases using $\approx |S|^{1/2+\widetilde O(1/\log(1/\epsilon))}$ time and queries to $G$ (which is tight up to the exact dependence on $\epsilon$ by Yoshida'2011, Chiplunkar-Kapralov-Khanna-Mousavifar-Peres'2018). Our result rests on a new view of the polynomial filtering idea recently introduced by~Kapralov, Kochetkova and Wrzos-Kaminska'2026, which, together with the observation that the classical birthday paradox style random walk sampling is best done in a somewhat dependent tree fashion, yields a novel {\em walk-tree sampling procedure} that, for any given noise tolerance, effectively removes noisy vertices from the graph while preserving clusters above the noise level. Our procedure handles any number of communities. If $G$ contains communities $C_1, \ldots, C_k$, we can decide whether $u$ and $v$ belong to the same community in time about the square root of their cluster size, even with arbitrary noise and no dependence on $k$. This yields a nearly optimal (up to the dependence on $1/\epsilon$) robust version of the long line of work on spectral clustering oracles~(Czumaj, Peng and Sohler'2015 and follow-up works).

Verbatim excerpt from the primary source abstract: "This yields a nearly optimal (up to the dependence on $1/\epsilon$) robust version of the long line of work on spectral clustering oracles~(Czumaj, Peng and Sohler'2015 and follow-up works)."

## Sources

- [Sublinear Time Clustering: Taming Random Walks in Arbitrary Noise (arXiv:2612.37239)](https://arxiv.org/abs/2612.37239)
