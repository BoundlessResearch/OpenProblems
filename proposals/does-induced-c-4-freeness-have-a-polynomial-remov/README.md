# Does induced $C_4$-freeness have a polynomial removal lemma, i.e. does every graph that is $\varepsilon$-far from induced $C_4$-free contain $\mathrm{poly}(\varepsilon)\,n^4$ induced copies of $C_4$?

## Question

An $n$-vertex graph $G$ is $\varepsilon$-far from induced $C_4$-free if at least $\varepsilon n^2$ vertex pairs must be changed (edges added or deleted) to make it contain no induced 4-cycle. Are there constants $c>0$ and $k\ge1$ such that every $n$-vertex graph that is $\varepsilon$-far from induced $C_4$-free contains at least $c\,\varepsilon^k n^4$ induced copies of $C_4$? Equivalently, is $q_{\text{ind-}C_4\text{-free}}(\varepsilon)=\mathrm{poly}(1/\varepsilon)$, i.e. is induced $C_4$-freeness testable with one-sided error by sampling $\mathrm{poly}(1/\varepsilon)$ vertices?

## Known

Gishboliner and Shapira, "Polynomial Property Testing" (arXiv:2508.16878), Conjecture 3.6: $q_{\text{ind-}C_4\text{-free}}(\varepsilon)=\mathrm{poly}(1/\varepsilon)$; "The first key open case for Problem 3.14 is the case $\mathcal{F}=\{C_4\}$ (i.e., Conjecture 3.6)." Their Theorem 3.5 (Alon–Shapira; Alon–Fox for $P_4$): the bound is polynomial for $F\in\{P_2,\overline{P_2},P_3,\overline{P_3},P_4\}$ and at least $(1/\varepsilon)^{\Omega(\log 1/\varepsilon)}$ for every other $F$ except $C_4$ and $\overline{C_4}$ (which behave identically), so $C_4$ is the only unresolved single-graph case. Gishboliner and Shapira proved $q_{\text{ind-}C_4\text{-free}}(\varepsilon)\le2^{\mathrm{poly}(1/\varepsilon)}$, replacing the tower-type bound from regularity; de Verclos proved a polynomial bound for chordality (no induced cycle of length at least 4). Related site entries on removal lemmas: the reduced Gishboliner–Tomon conjecture for ordered forests and arithmetic removal with polynomial bounds (CS-F-GRPH-0188, CS-F-GRPH-0189, CS-F-GRPH-0411). arXiv and web searches in December 2026 found no resolution.

## Sources

- [Polynomial Property Testing](https://arxiv.org/abs/2508.16878)
