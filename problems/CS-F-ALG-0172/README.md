# Is there a deterministic linear-time algorithm that properly edge-colours every graph of maximum degree $\Delta$ with $2\Delta-1$ colours?

## Question

Given a simple graph $G$ with $n$ vertices, $m$ edges and maximum degree $\Delta$ (as adjacency lists, on a word-RAM with $\Theta(\log(n+m))$-bit words), compute a proper edge colouring $c:E(G)\to\{0,\dots,2\Delta-2\}$, i.e. one in which edges sharing an endpoint receive different colours. Is there a deterministic algorithm doing this in worst-case $O(n+m)$ time (equivalently $O(m)$ for graphs without isolated vertices)?

## Known

Bernshteyn and Dhawan (A linear-time algorithm for $(1+\varepsilon)\Delta$-edge-coloring, arXiv:2407.04887, Section 1.1) write: "Developing deterministic linear-time edge-coloring algorithms remains a major open problem. Even with $2\Delta-1$ colors, the best currently known deterministic algorithm has running time $O(m\log\Delta)$", citing Sinnamon (2021) and Bhattacharya, Chakrabarty, Henzinger and Nanongkai (2018). Their own linear-time algorithm for $(1+\varepsilon)\Delta$ colours is randomized. On the deterministic side, Elkin and Khuzman (arXiv:2401.10538) give $(1+\varepsilon)\Delta$ colours in $O(m\log n/\varepsilon)$ time, and Assadi, Behnezhad, Bhattacharya, Costa, Solomon and Zhang (Vizing's Theorem in Deterministic Almost-Linear Time, arXiv:2510.12619, October 2025) give $(\Delta+1)$ colours in $m\cdot2^{O(\sqrt{\log\Delta})}\log n$ time; neither is linear or beats $O(m\log\Delta)$ for $2\Delta-1$ colours. arXiv searches (edge coloring in the title with deterministic in the abstract; edge, coloring and linear in the title) and a web search in December 2026 found no deterministic linear-time algorithm. Related site entries concern other models: two-party communication (CS-A-DIST-0005), LOCAL (CS-A-DIST-0072, CS-A-DIST-0084), NC (CS-A-PAR-0009) and streaming.

## Sources

- [A linear-time algorithm for $(1+\varepsilon)\Delta$-edge-coloring](https://arxiv.org/abs/2407.04887)
- [Vizing's Theorem in Deterministic Almost-Linear Time](https://arxiv.org/abs/2510.12619)
