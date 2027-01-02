# Tightening the Polylogarithmic Overhead and Derandomizing Universally Optimal CONGEST Broadcast

## Question

Emdin, Guerraoui, and Paramonov (arXiv:2612.30928v1, Dec 2026) resolve Ghaffari's ICALP 2015 open question by giving a randomized distributed CONGEST algorithm for broadcasting $k$ messages on any $n$-node network $G$ in $O(\mathrm{OPT}(G, k) \cdot \log^3 n)$ rounds with high probability, where $\mathrm{OPT}(G, k)$ is the optimal topology-dependent broadcast round complexity, using distributed mirror-prox with Sherman's regularizer to pack short low-congestion paths. Determine the sharp universal-optimality overhead for CONGEST multi-packet broadcast: (1) tighten the randomized upper bound from $O(\mathrm{OPT} \cdot \log^3 n)$ to $O(\mathrm{OPT} \cdot \log n)$ or $O(\mathrm{OPT})$ (or prove an unconditional super-constant universal-optimality lower bound in CONGEST); and (2) design a deterministic CONGEST broadcast algorithm achieving $O(\mathrm{OPT} \cdot \mathrm{polylog}\, n)$ rounds without randomization.

## Known

Universally optimal broadcast primitives govern collective communication in large-scale distributed training and scientific simulations on arbitrary network topologies, where logarithmic factors directly dictate wall-clock scaling.

## Sources

- [Universally Optimal CONGEST Broadcast (arXiv:2612.30928)](https://arxiv.org/abs/2612.30928)
